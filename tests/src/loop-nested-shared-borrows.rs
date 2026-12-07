//@ [!lean] skip
#![feature(register_tool)]
#![register_tool(verify)]

pub struct Table<'a> {
    pub values: &'a [u8; 3],
}

impl Table<'_> {
    pub fn sum(&self, len: usize) -> u32 {
        let mut sum = 0;
        let mut i = 0;
        while i < len {
            sum += self.values[i] as u32;
            i += 1;
        }
        sum
    }
}

#[derive(Clone, Copy)]
pub struct StaticTable {
    pub values: &'static [u8; 3],
}

impl StaticTable {
    pub fn sum_copy(&self, len: usize) -> u32 {
        let table = *self;
        let mut sum = 0;
        let mut i = 0;
        while i < len {
            sum += table.values[i] as u32;
            i += 1;
        }
        sum
    }
}

static TABLE: [u8; 3] = [4, 2, 8];

#[verify::test]
pub fn test_sums() {
    let mut values = [1, 3, 5];
    assert!(Table { values: &values }.sum(3) == 9);
    values[1] = 7;
    assert!(Table { values: &values }.sum(2) == 8);
    assert!(StaticTable { values: &TABLE }.sum_copy(3) == 14);
    assert!(StaticTable { values: &TABLE }.sum_copy(0) == 0);
}
