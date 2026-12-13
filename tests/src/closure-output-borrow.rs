//@ [!lean] skip
//! A closure that returns a borrow of its argument or of its captured state.
pub fn second<'a>(x: &'a (u64, u32)) -> &'a u32 {
    let c = |p: &'a (u64, u32)| &p.1;
    c(x)
}

pub fn captured<'a>(v: &'a (u64, u32)) -> &'a u64 {
    let c = || &v.0;
    c()
}
