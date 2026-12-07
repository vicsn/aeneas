//@ [!lean] skip
//@ charon-args=--monomorphize-mut
//! With `--monomorphize-mut`, Charon copies the items instantiated with
//! `&mut` (e.g., `new_key::<&mut _>`). Give the copies names which don't clash
//! with the names of the generic items.

pub trait CryptoRng {
    fn next(&mut self) -> u64;
}

impl<R: CryptoRng> CryptoRng for &mut R {
    fn next(&mut self) -> u64 {
        (**self).next()
    }
}

pub struct Counter(pub u64);

impl CryptoRng for Counter {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        self.0
    }
}

pub fn new_key(mut rng: impl CryptoRng) -> u64 {
    rng.next()
}

/// Two keys from one generator: both calls use `new_key::<&mut Counter>`.
pub fn two_keys(rng: &mut Counter) -> (u64, u64) {
    let a = new_key(&mut *rng);
    let b = new_key(&mut *rng);
    (a, b)
}

/// The trait is only implemented for a mutable borrow: the implementation
/// implements the copy `CryptoRng::<&mut _>` for `Doubler`.
pub struct Doubler(pub u64);

impl CryptoRng for &mut Doubler {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(2);
        self.0
    }
}

pub fn double_key(rng: &mut Doubler) -> u64 {
    new_key(rng)
}
