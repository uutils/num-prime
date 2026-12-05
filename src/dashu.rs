//! Pollard's rho over Montgomery arithmetic for [`UBig`].
//!
//! This mirrors [`crate::montgomery`], which serves the `num-bigint` backend:
//! the generic [`pollard_rho`][crate::factor::pollard_rho] pays a full
//! division per modular multiplication, while Montgomery form replaces them
//! with multiplication-only REDC steps. The reduction machinery comes from
//! `dashu-int`'s [`MontgomeryRepr`], which is also the reducer behind
//! [`UBigMint`][crate::detail::UBigMint].
//!
//! Only enabled when the `big-int` feature is absent: when both backends are
//! compiled in, the factorization split keeps using the original `num-bigint`
//! path for all types.

use crate::traits::BitTest;
use crate::wide::Split;
use dashu_int::{monty::MontgomeryRepr, UBig};
use num_integer::Integer;

/// Pollard's rho with Floyd's cycle detection and batched gcds, over Montgomery arithmetic.
///
/// Both walkers live in Montgomery form; their differences accumulate into
/// `prod`, whose gcd with `n` is taken once per batch. When the sequence
/// cycles without splitting `n`, the polynomial constant `c` moves on.
fn rho(n: &UBig) -> UBig {
    /// Differences accumulated into `prod` per gcd. A bigger batch trades
    /// steps wasted past the split for fewer of the gcds, which dominate.
    const BATCH: usize = 128;

    let ring = MontgomeryRepr::new(n.clone());
    let one = ring.reduce(UBig::ONE);
    // 2 in Montgomery form, the common starting point of both walkers.
    let start = ring.reduce(UBig::from(2u8));
    let zero = ring.reduce(UBig::ZERO);

    let mut tortoise = start.clone();
    let mut hare = start.clone();
    let mut prod = one;

    // The walkers start equal, so the first pass picks the opening polynomial.
    // Until then c is a sentinel. Starting at 1 makes x^2 + 2 the first
    // polynomial, which performed better than x^2 + 1 in the BigUint benchmarks.
    let mut c: u64 = 1;
    // The first pass initializes the Montgomery constant, then restarts update it.
    let mut add = zero.clone();
    let mut steps = 0usize;
    loop {
        if tortoise == hare {
            // The sequence cycled without splitting n: start over under the
            // next polynomial, keeping what prod holds.
            c += 1;
            add = ring.reduce(UBig::from(c));
            tortoise = start.clone();
            hare = start.clone();
        }

        let next = &prod * &(&tortoise - &hare);
        // Keep the last nonzero product so its gcd cannot be n.
        if next != zero {
            prod = next;
        }

        // The tortoise takes one step, the hare two.
        tortoise = &tortoise.sqr() + &add;
        hare = &(&hare.sqr() + &add).sqr() + &add;

        steps += 1;
        if steps == BATCH {
            steps = 0;
            // one REDC per batch converts the product back to plain form
            let gcd = prod.residue().gcd(n);
            if !gcd.is_one() {
                return gcd;
            }
        }
    }
}

/// Widen an arbitrary integer into a [`UBig`], bit by bit.
///
/// This is only ever called on targets that do not fit in a `u128`, where the
/// cost is negligible next to the factorization that follows.
pub(crate) fn to_ubig<T: BitTest>(x: &T) -> UBig {
    UBig::from_le_bytes(&crate::wide::to_le_bytes(x))
}

/// Narrow a [`UBig`] back into the caller's integer type.
///
/// The value must fit in `T`'s range; this is only called on divisor results
/// of the factorization split, which divide the original (already-`T`) target.
pub(crate) fn from_ubig<T: Integer + Clone + num_traits::FromPrimitive>(x: &UBig) -> Option<T> {
    crate::wide::from_le_bytes(&x.to_le_bytes())
}

/// Split the odd composite `n`, which must be larger than `u128::MAX`.
pub(crate) fn divisor(n: &UBig) -> Split<UBig> {
    Split::find(n, rho)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wide::perfect_power;
    use num_traits::One;

    fn parse(s: &str) -> UBig {
        s.parse().unwrap()
    }

    #[test]
    fn rho_finds_factor() {
        // 2^67 - 1 = 193707721 * 761838257287
        let n = parse("147573952589676412927");
        let d = rho(&n);
        assert!(d > UBig::one() && d < n);
        assert_eq!(&n % &d, UBig::ZERO);
    }

    #[test]
    fn divisor_splits_semiprime() {
        let n = parse("1180591625390335725871");
        match divisor(&n) {
            Split::Divisor(d) => {
                assert!(d > UBig::one() && d < n);
                assert_eq!(&n % &d, UBig::ZERO);
            }
            Split::Power(..) => panic!("not a perfect power"),
        }
    }

    #[test]
    fn perfect_power_detection() {
        // 34359738421^7, which Pollard's rho cannot split at all
        let base = parse("34359738421");
        let x = base.pow(7usize);
        assert_eq!(perfect_power(&x), Some((base, 7)));

        assert_eq!(perfect_power(&parse("1180591625390335725871")), None);
    }

    #[test]
    fn ubig_roundtrip() {
        let n = parse("123456789012345678901234567890123456789");
        let narrow: u128 = from_ubig(&n).unwrap();
        assert_eq!(UBig::from(narrow), n);

        let narrow: u32 = from_ubig(&parse("42")).unwrap();
        assert_eq!(narrow, 42);
        assert_eq!(from_ubig::<u32>(&n), None);
        assert_eq!(from_ubig::<u64>(&n), None);
    }
}
