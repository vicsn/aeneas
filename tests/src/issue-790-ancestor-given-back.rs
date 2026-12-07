//@ [!lean] skip
// Issues: https://github.com/AeneasVerif/aeneas/issues/790
//
// The backward function of a region group may end the abstraction which
// consumed the output of another region group (here the backward function for
// `'a` ends the abstraction for the anonymous region of `&mut self`). The
// values given back by this abstraction are not inputs of the backward
// function, but the backward functions of the calls (`pick`, `id`) consume
// them: this code must be dead.

fn pick(v: &mut Vec<u32>) -> &mut u32 {
    &mut v[0]
}

fn pick_opt(v: &mut Vec<u32>) -> Option<&mut u32> {
    v.get_mut(0)
}

fn id(x: &mut u32) -> &mut u32 {
    x
}

pub struct C<'a> {
    e: Vec<u32>,
    f: u32,
    o: &'a mut u32,
}

impl<'a> C<'a> {
    /// The output borrows a field which is not borrowed for `'a`
    pub fn head_mut(&mut self) -> &mut u32 {
        pick(&mut self.e)
    }

    /// The output borrows the value borrowed for `'a`
    pub fn o_mut(&mut self) -> &mut u32 {
        id(&mut *self.o)
    }

    /// The function updates the value borrowed for `'a` before and after the call
    pub fn f_mut(&mut self) -> &mut u32 {
        *self.o += 1;
        let r = id(&mut self.f);
        *self.o += 2;
        r
    }

    /// The output borrows the field or the value borrowed for `'a`
    pub fn select_mut(&mut self, b: bool) -> &mut u32 {
        let r = if b { id(&mut self.f) } else { id(&mut *self.o) };
        *r += 1;
        r
    }

    /// The output is an enumeration
    pub fn head_opt_mut(&mut self) -> Option<&mut u32> {
        match pick_opt(&mut self.e) {
            Some(r) => {
                *r += 1;
                Some(r)
            }
            None => None,
        }
    }
}

pub struct S<'a> {
    o: &'a mut [u32],
}

impl<'a> S<'a> {
    /// The output contains two borrows
    pub fn split_mut(&mut self) -> (&mut [u32], &mut [u32]) {
        self.o.split_at_mut(1)
    }
}

pub fn deref_mut<'a, 'b>(x: &'b mut &'a mut u32) -> &'b mut u32 {
    id(&mut **x)
}
