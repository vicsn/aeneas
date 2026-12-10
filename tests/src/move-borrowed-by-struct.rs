//@ [!lean] skip
//! We move a value which is mutably borrowed through a structure, after we
//! mutably borrowed the structure to call a function: the region abstraction
//! of the call gives back a symbolic structure, then we end the region of the
//! borrow it contains. We used to greedily expand this dead borrow, which
//! failed with an internal error.

pub struct Cursor<'a> {
    values: &'a mut Vec<u32>,
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn new(values: &'a mut Vec<u32>) -> Self {
        Cursor { values, pos: 0 }
    }

    pub fn next(&mut self) -> Option<&u32> {
        if self.pos < self.values.len() {
            let i = self.pos;
            self.pos += 1;
            Some(&self.values[i])
        } else {
            None
        }
    }

    pub fn finish(&mut self) {
        self.values.push(0);
    }

    pub fn pos(&mut self) -> usize {
        self.pos
    }
}

pub fn finish(values: Vec<u32>) -> (usize, Vec<u32>) {
    let mut values = values;
    let mut cursor = Cursor::new(&mut values);
    cursor.finish();
    let pos = cursor.pos();
    (pos, values)
}

/// The cursor is in an inner block: this was already supported
pub fn finish_block(values: Vec<u32>) -> (usize, Vec<u32>) {
    let mut values = values;
    let pos = {
        let mut cursor = Cursor::new(&mut values);
        cursor.finish();
        cursor.pos()
    };
    (pos, values)
}

pub fn walk(values: Vec<u32>, steps: usize) -> (usize, Vec<u32>) {
    let mut values = values;
    let mut cursor = Cursor::new(&mut values);
    let mut stepped = 0;
    while stepped < steps {
        match cursor.next() {
            Some(_) => stepped += 1,
            None => stepped = steps,
        }
    }
    cursor.finish();
    let pos = cursor.pos();
    (pos, values)
}
