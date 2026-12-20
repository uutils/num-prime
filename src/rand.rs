use crate::mint::SmallMint;
#[cfg(feature = "dashu-int")]
use crate::mint::UBigMint;
use crate::nt_funcs::{is_prime, is_prime64, next_prime};
#[cfg(any(feature = "big-int", feature = "dashu-int"))]
use crate::primality::{PrimalityBase, PrimalityRefBase};
use crate::{PrimalityTestConfig, RandPrime};
#[cfg(feature = "dashu-int")]
use dashu_int::{rand::UniformBits, UBig};
#[cfg(feature = "big-int")]
use num_bigint::{BigUint, RandBigInt};
#[cfg(any(feature = "big-int", feature = "dashu-int"))]
use num_traits::CheckedAdd;
#[cfg(feature = "dashu-int")]
use rand::distributions::Distribution as _;
use rand::Rng;

macro_rules! impl_randprime_prim {
    ($($T:ty)*) => {$(
        impl<R: Rng> RandPrime<$T> for R {
            #[inline]
            fn gen_prime(&mut self, bit_size: usize, _: Option<PrimalityTestConfig>) -> $T {
                if bit_size > (<$T>::BITS as usize) {
                    panic!("The given bit size limit exceeded the capacity of the integer type!")
                }
                // Below two bits there is no prime to return within the width.
                assert!(bit_size >= 2, "The given bit size is too small to hold a prime!");

                loop {
                    let t: $T = self.gen();
                    let t = (t >> (<$T>::BITS - bit_size as u32)) | 1; // filter even numbers
                    if is_prime64(t as u64) {
                        break t
                    } else if let Some(p) = next_prime(&t, None) {
                        // deterministic primality test will be used for integers under u64
                        // next_prime can step past the requested width -- for 12 bits,
                        // 4095 gives 4099 -- so draw again rather than widen.
                        if bit_size as u32 == <$T>::BITS || p >> (bit_size as u32) == 0 {
                            break p
                        }
                    }
                }
            }

            #[inline]
            fn gen_prime_exact(&mut self, bit_size: usize, _: Option<PrimalityTestConfig>) -> $T {
                if bit_size > (<$T>::BITS as usize) {
                    panic!("The given bit size limit exceeded the capacity of the integer type!")
                }
                // Below two bits there is no prime to return within the width.
                assert!(bit_size >= 2, "The given bit size is too small to hold a prime!");

                loop {
                    let t: $T = self.gen();
                    let t = (t >> (<$T>::BITS - bit_size as u32)) | 1 | (1 << (bit_size - 1));
                    if is_prime64(t as u64) {
                        break t
                    } else if let Some(p) = next_prime(&t, None) {
                        // deterministic primality test will be used for integers under u64
                        // next_prime can step past the requested width -- for 12 bits,
                        // 4095 gives 4099 -- so draw again rather than widen.
                        if bit_size as u32 == <$T>::BITS || p >> (bit_size as u32) == 0 {
                            break p
                        }
                    }
                }
            }

            #[inline]
            fn gen_safe_prime(&mut self, bit_size: usize) -> $T {
                loop {
                    // deterministic primality test will be used for integers under u64
                    let p = self.gen_prime(bit_size, None);

                    // test (p-1)/2
                    if is_prime64((p >> 1) as u64) {
                        break p
                    }
                    // test 2p+1
                    if let Some(p2) = p.checked_mul(2).and_then(|v| v.checked_add(1)) {
                        if is_prime64(p2 as u64) {
                            break p2
                        }
                    }
                }
            }

            #[inline]
            fn gen_safe_prime_exact(&mut self, bit_size: usize) -> $T {
                loop {
                    // deterministic primality test will be used for integers under u64
                    let p: $T = self.gen_prime_exact(bit_size, None);

                    // test (p-1)/2
                    if is_prime64((p >> 1) as u64) {
                        break p
                    }
                }
            }
        }
    )*}
}
impl_randprime_prim!(u8 u16 u32 u64);

impl<R: Rng> RandPrime<u128> for R {
    #[inline]
    fn gen_prime(&mut self, bit_size: usize, config: Option<PrimalityTestConfig>) -> u128 {
        assert!(
            bit_size <= (u128::BITS as usize),
            "The given bit size limit exceeded the capacity of the integer type!"
        );
        // Below two bits there is no prime to return within the width.
        assert!(
            bit_size >= 2,
            "The given bit size is too small to hold a prime!"
        );

        loop {
            let t: u128 = self.gen();
            let t = (t >> (u128::BITS - bit_size as u32)) | 1; // filter even numbers
            if is_prime(&SmallMint::from(t), config).probably() {
                break t;
            } else if let Some(p) = next_prime(&t, None) {
                // deterministic primality test will be used for integers under u64
                // next_prime can step past the requested width; draw again if it did.
                if bit_size as u32 == u128::BITS || p >> (bit_size as u32) == 0 {
                    break p;
                }
            }
        }
    }

    #[inline]
    fn gen_prime_exact(&mut self, bit_size: usize, config: Option<PrimalityTestConfig>) -> u128 {
        assert!(
            bit_size <= (u128::BITS as usize),
            "The given bit size limit exceeded the capacity of the integer type!"
        );
        // Below two bits there is no prime to return within the width.
        assert!(
            bit_size >= 2,
            "The given bit size is too small to hold a prime!"
        );

        loop {
            let t: u128 = self.gen();
            let t = (t >> (u128::BITS - bit_size as u32)) | 1 | (1 << (bit_size - 1));
            if is_prime(&SmallMint::from(t), config).probably() {
                break t;
            } else if let Some(p) = next_prime(&t, None) {
                // deterministic primality test will be used for integers under u64
                // next_prime can step past the requested width; draw again if it did.
                if bit_size as u32 == u128::BITS || p >> (bit_size as u32) == 0 {
                    break p;
                }
            }
        }
    }

    #[inline]
    fn gen_safe_prime(&mut self, bit_size: usize) -> u128 {
        loop {
            let config = Some(PrimalityTestConfig::strict());
            let p = self.gen_prime(bit_size, config);
            if is_prime(&SmallMint::from(p >> 1), config).probably() {
                break p;
            }
            if let Some(p2) = p.checked_mul(2).and_then(|v| v.checked_add(1)) {
                if is_prime(&p2, config).probably() {
                    break p2;
                }
            }
        }
    }

    #[inline]
    fn gen_safe_prime_exact(&mut self, bit_size: usize) -> u128 {
        loop {
            let config = Some(PrimalityTestConfig::strict());
            let p = self.gen_prime_exact(bit_size, config);
            if is_prime(&SmallMint::from(p >> 1), config).probably() {
                break p;
            }
        }
    }
}

#[cfg(feature = "big-int")]
impl<R: Rng> RandPrime<BigUint> for R {
    #[inline]
    fn gen_prime(&mut self, bit_size: usize, config: Option<PrimalityTestConfig>) -> BigUint {
        gen_prime_wide(bit_size, config, || sample_biguint(self, bit_size, false))
    }

    #[inline]
    fn gen_prime_exact(&mut self, bit_size: usize, config: Option<PrimalityTestConfig>) -> BigUint {
        gen_prime_wide(bit_size, config, || sample_biguint(self, bit_size, true))
    }

    #[inline]
    fn gen_safe_prime(&mut self, bit_size: usize) -> BigUint {
        gen_safe_prime_wide(
            |config| self.gen_prime(bit_size, config),
            Some(|p| (p << 1usize) + 1u8),
        )
    }

    #[inline]
    fn gen_safe_prime_exact(&mut self, bit_size: usize) -> BigUint {
        gen_safe_prime_wide(|config| self.gen_prime_exact(bit_size, config), None)
    }
}

#[cfg(feature = "big-int")]
fn sample_biguint(rng: &mut impl Rng, bit_size: usize, exact: bool) -> BigUint {
    let mut t = rng.gen_biguint(bit_size as u64);
    t.set_bit(0, true);
    if exact {
        t.set_bit(bit_size as u64 - 1, true);
    }
    t
}

#[cfg(feature = "dashu-int")]
impl<R: Rng> RandPrime<UBigMint> for R {
    #[inline]
    fn gen_prime(&mut self, bit_size: usize, config: Option<PrimalityTestConfig>) -> UBigMint {
        gen_prime_wide(bit_size, config, || sample_ubig(self, bit_size, false))
    }

    #[inline]
    fn gen_prime_exact(
        &mut self,
        bit_size: usize,
        config: Option<PrimalityTestConfig>,
    ) -> UBigMint {
        gen_prime_wide(bit_size, config, || sample_ubig(self, bit_size, true))
    }

    #[inline]
    fn gen_safe_prime(&mut self, bit_size: usize) -> UBigMint {
        gen_safe_prime_wide(
            |config| self.gen_prime(bit_size, config),
            Some(|p| &p + &p + &UBigMint::from(UBig::ONE)),
        )
    }

    #[inline]
    fn gen_safe_prime_exact(&mut self, bit_size: usize) -> UBigMint {
        gen_safe_prime_wide(|config| self.gen_prime_exact(bit_size, config), None)
    }
}

#[cfg(feature = "dashu-int")]
fn sample_ubig(rng: &mut impl Rng, bit_size: usize, exact: bool) -> UBigMint {
    let mut t: UBig = UniformBits::new(bit_size).sample(rng);
    t.set_bit(0);
    if exact {
        t.set_bit(bit_size - 1);
    }
    UBigMint::from(t)
}

/// Test each sampled odd candidate and walk forward within the requested width.
#[cfg(any(feature = "big-int", feature = "dashu-int"))]
fn gen_prime_wide<T: PrimalityBase + CheckedAdd>(
    bit_size: usize,
    config: Option<PrimalityTestConfig>,
    mut sample: impl FnMut() -> T,
) -> T
where
    for<'r> &'r T: PrimalityRefBase<T>,
{
    assert!(
        bit_size >= 2,
        "The given bit size is too small to hold a prime!"
    );
    loop {
        let t = sample();
        if is_prime(&t, config).probably() {
            return t;
        }
        if let Some(p) = next_prime(&t, config) {
            // The next prime can exceed the requested width. In that case, sample again.
            if p.bits() <= bit_size {
                return p;
            }
        }
    }
}

#[cfg(any(feature = "big-int", feature = "dashu-int"))]
fn gen_safe_prime_wide<T: PrimalityBase>(
    mut gen_prime: impl FnMut(Option<PrimalityTestConfig>) -> T,
    twice_plus_one: Option<fn(T) -> T>,
) -> T
where
    for<'r> &'r T: PrimalityRefBase<T>,
{
    let config = Some(PrimalityTestConfig::strict());
    loop {
        let p = gen_prime(config);
        if is_prime(&(&p >> 1usize), config).probably() {
            return p;
        }
        // Testing 2p + 1 is only an option when the width need not be exact.
        if let Some(double) = twice_plus_one {
            let p2 = double(p);
            if is_prime(&p2, config).probably() {
                return p2;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nt_funcs::is_safe_prime;

    #[test]
    fn rand_prime() {
        let mut rng = rand::thread_rng();

        // test random prime generation for each size
        let p: u8 = rng.gen_prime(8, None);
        assert!(is_prime64(u64::from(p)));
        let p: u16 = rng.gen_prime(16, None);
        assert!(is_prime64(u64::from(p)));
        let p: u32 = rng.gen_prime(32, None);
        assert!(is_prime64(u64::from(p)));
        let p: u64 = rng.gen_prime(64, None);
        assert!(is_prime64(p));
        let p: u128 = rng.gen_prime(128, None);
        assert!(is_prime(&p, None).probably());

        // test random safe prime generation
        let p: u8 = rng.gen_safe_prime(8);
        assert!(is_safe_prime(&p).probably());
        let p: u32 = rng.gen_safe_prime(32);
        assert!(is_safe_prime(&p).probably());
        let p: u128 = rng.gen_safe_prime(128);
        assert!(is_safe_prime(&p).probably());

        #[cfg(feature = "big-int")]
        {
            let p: BigUint = rng.gen_prime(512, None);
            assert!(is_prime(&p, None).probably());
            let p: BigUint = rng.gen_safe_prime(192);
            assert!(is_safe_prime(&p).probably());
        }

        // test bit size limit
        let p: u16 = rng.gen_prime(12, None);
        assert!(p < (1 << 12));
        let p: u32 = rng.gen_prime(24, None);
        assert!(p < (1 << 24));
    }

    /// `next_prime` steps past the requested width once in every 2048 odd
    /// draws at 12 bits -- 4095 gives 4099 -- which is rare enough that the
    /// bound assertions above reached CI as a flake rather than a failure.
    /// Draw enough times to make the boundary a certainty instead.
    #[test]
    fn rand_prime_stays_within_the_bit_size() {
        let mut rng = rand::thread_rng();
        for _ in 0..50_000 {
            let p: u16 = rng.gen_prime(12, None);
            assert!(p < (1 << 12), "{} is wider than 12 bits", p);
            let p: u16 = rng.gen_prime_exact(12, None);
            assert!(
                (1 << 11..1 << 12).contains(&p),
                "{} is not exactly 12 bits",
                p
            );
        }
    }

    #[cfg(any(feature = "big-int", feature = "dashu-int"))]
    #[test]
    fn wide_prime_search_resamples_after_exceeding_width() {
        let mut candidates = [4095u64, 4093].into_iter();
        let prime = gen_prime_wide(12, None, || candidates.next().unwrap());
        assert_eq!(prime, 4093);
    }

    #[test]
    fn rand_prime_exact() {
        let mut rng = rand::thread_rng();

        // test exact size prime generation
        let p: u8 = rng.gen_prime_exact(8, None);
        assert!(is_prime64(u64::from(p)));
        assert_eq!(p.leading_zeros(), 0);
        let p: u32 = rng.gen_prime_exact(32, None);
        assert!(is_prime64(u64::from(p)));
        assert_eq!(p.leading_zeros(), 0);
        let p: u128 = rng.gen_prime_exact(128, None);
        assert!(is_prime(&p, None).probably());
        assert_eq!(p.leading_zeros(), 0);

        // test random safe prime generation
        let p: u8 = rng.gen_safe_prime_exact(8);
        assert!(is_safe_prime(&p).probably());
        assert_eq!(p.leading_zeros(), 0);
        let p: u32 = rng.gen_safe_prime_exact(32);
        assert!(is_safe_prime(&p).probably());
        assert_eq!(p.leading_zeros(), 0);
        let p: u128 = rng.gen_safe_prime_exact(128);
        assert!(is_safe_prime(&p).probably());
        assert_eq!(p.leading_zeros(), 0);

        #[cfg(feature = "big-int")]
        {
            let p: BigUint = rng.gen_prime_exact(192, None);
            assert!(is_prime(&p, None).probably());
            assert_eq!(p.bits(), 192);
            let p: BigUint = rng.gen_safe_prime_exact(192);
            assert!(is_safe_prime(&p).probably());
            assert_eq!(p.bits(), 192);
        }
    }
}
