//@ [!lean] skip
//! Code generic over an `ExactSizeIterator` calls `len` through the trait instance.

pub fn len_and_first<I>(elements: I) -> Option<(usize, I::Item)>
where
    I: IntoIterator,
    I::IntoIter: ExactSizeIterator,
{
    let mut it = elements.into_iter();
    let n = it.len();
    it.next().map(|e| (n, e))
}
