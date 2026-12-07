//@ [!lean] skip
//@ charon-args=--opaque=crate::opaque
//@ aeneas-args=-opaque-returns-self opaque_returns_self::opaque::{opaque_returns_self::Transcript}::commit
//! Opaque functions declared to return a reborrow of their argument: their
//! backward function is the identity.
pub struct Transcript {
    pub state: u64,
}

pub mod opaque {
    use super::Transcript;

    impl Transcript {
        pub fn new() -> Self {
            Transcript { state: 0 }
        }

        /// Declared with `-opaque-returns-self`
        pub fn commit(&mut self, x: u64) -> &mut Self {
            self.state ^= x;
            self
        }

        /// Not declared: the backward function is opaque
        pub fn state_mut(&mut self) -> &mut u64 {
            &mut self.state
        }

        pub fn get(&self) -> u64 {
            self.state
        }
    }
}

pub fn commit_chain(t: &mut Transcript) {
    t.commit(1).commit(2).commit(3);
}

pub fn commit_get(mut t: Transcript) -> (u64, Transcript) {
    let x = t.commit(1).get();
    (x, t)
}

pub fn commit_write(t: &mut Transcript) {
    let t = t.commit(1);
    t.state = 0;
    *t.state_mut() = 1;
}

pub fn commit_new() -> Transcript {
    let mut t = Transcript::new();
    t.commit(1).commit(2);
    t
}
