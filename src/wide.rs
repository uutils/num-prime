//! Shared helpers for the optional wide integer factorization backends.

use crate::traits::BitTest;
use num_integer::{Integer, Roots};
use num_traits::{FromPrimitive, Pow};

/// A proper divisor or a perfect power given by its root and exponent.
pub(crate) enum Split<T> {
    Divisor(T),
    Power(T, u32),
}

impl<T: BitTest + Roots> Split<T>
where
    for<'a> &'a T: Pow<u32, Output = T>,
{
    pub(crate) fn find(n: &T, rho: impl FnOnce(&T) -> T) -> Self {
        match perfect_power(n) {
            Some((root, exp)) => Self::Power(root, exp),
            None => Self::Divisor(rho(n)),
        }
    }
}

/// Return an exact root and prime exponent before trying Pollard's rho.
pub(crate) fn perfect_power<T: BitTest + Roots>(x: &T) -> Option<(T, u32)>
where
    for<'a> &'a T: Pow<u32, Output = T>,
{
    for e in 2..=x.bits() as u32 {
        if (2..).take_while(|d| d * d <= e).any(|d| e % d == 0) {
            continue;
        }
        let root = x.nth_root(e);
        if root.is_one() {
            break;
        }
        if (&root).pow(e) == *x {
            return Some((root, e));
        }
    }
    None
}

pub(crate) fn to_le_bytes<T: BitTest>(x: &T) -> Vec<u8> {
    let mut bytes = vec![0u8; (x.bits() + 7) / 8];
    for i in 0..x.bits() {
        if x.bit(i) {
            bytes[i / 8] |= 1 << (i % 8);
        }
    }
    bytes
}

pub(crate) fn from_le_bytes<T: Integer + Clone + FromPrimitive>(bytes: &[u8]) -> Option<T> {
    if bytes.len() <= 8 {
        let mut small = [0u8; 8];
        small[..bytes.len()].copy_from_slice(bytes);
        return T::from_u64(u64::from_le_bytes(small));
    }
    if bytes.len() <= 16 {
        let mut small = [0u8; 16];
        small[..bytes.len()].copy_from_slice(bytes);
        return T::from_u128(u128::from_le_bytes(small));
    }

    let shift = T::from_u64(1u64 << 32)?;
    let mut acc = T::zero();
    for chunk in bytes.chunks(4).rev() {
        let mut digit = [0u8; 4];
        digit[..chunk.len()].copy_from_slice(chunk);
        acc = acc * shift.clone() + T::from_u32(u32::from_le_bytes(digit))?;
    }
    Some(acc)
}
