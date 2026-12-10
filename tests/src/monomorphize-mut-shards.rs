//@ [!lean] skip
//@ charon-args=--monomorphize-mut=except-types
//! A view of a buffer of shards (a struct which holds a mutable borrow of a slice), methods
//! which return mutable borrows of several shards, and generic transforms which are
//! instantiated with types which hold such views. With `--monomorphize-mut`, Charon copies
//! the generic functions and the traits for these types, so that their translations have the
//! backward functions which give the borrowed buffer back.
pub type Chunk = [u8; 4];
pub type Shard = [Chunk];

pub struct ShardsRefMut<'a> {
    shard_count: usize,
    shard_chunk_count: usize,
    data: &'a mut [Chunk],
}

impl<'a> ShardsRefMut<'a> {
    pub fn new(shard_count: usize, shard_chunk_count: usize, data: &'a mut [Chunk]) -> Self {
        let chunk_count = shard_count * shard_chunk_count;
        assert!(data.len() >= chunk_count);
        Self { shard_count, shard_chunk_count, data: &mut data[..chunk_count] }
    }

    pub fn len(&self) -> usize {
        self.shard_count
    }

    pub fn reborrow(&mut self) -> ShardsRefMut<'_> {
        ShardsRefMut { shard_count: self.shard_count, shard_chunk_count: self.shard_chunk_count, data: self.data }
    }

    pub fn dist2_mut(&mut self, mut pos: usize, mut dist: usize) -> (&mut Shard, &mut Shard) {
        assert!(pos < self.shard_count && dist > 0 && dist < self.shard_count - pos);
        pos *= self.shard_chunk_count;
        dist *= self.shard_chunk_count;
        let (a, b) = self.data[pos..].split_at_mut(dist);
        (&mut a[..self.shard_chunk_count], &mut b[..self.shard_chunk_count])
    }

    pub fn dist4_mut(&mut self, mut pos: usize, mut dist: usize) -> (&mut Shard, &mut Shard, &mut Shard, &mut Shard) {
        assert!(pos < self.shard_count && dist > 0 && dist <= (self.shard_count - 1 - pos) / 3);
        pos *= self.shard_chunk_count;
        dist *= self.shard_chunk_count;
        let (ab, cd) = self.data[pos..].split_at_mut(dist * 2);
        let (a, b) = ab.split_at_mut(dist);
        let (c, d) = cd.split_at_mut(dist);
        (
            &mut a[..self.shard_chunk_count],
            &mut b[..self.shard_chunk_count],
            &mut c[..self.shard_chunk_count],
            &mut d[..self.shard_chunk_count],
        )
    }

    pub fn split_at_mut(&mut self, mid: usize) -> (ShardsRefMut<'_>, ShardsRefMut<'_>) {
        assert!(mid <= self.shard_count);
        let (a, b) = self.data.split_at_mut(mid * self.shard_chunk_count);
        (
            ShardsRefMut::new(mid, self.shard_chunk_count, a),
            ShardsRefMut::new(self.shard_count - mid, self.shard_chunk_count, b),
        )
    }

    pub fn flat2_mut(&mut self, mut x: usize, mut y: usize, mut count: usize) -> (&mut Shard, &mut Shard) {
        assert!(x <= self.shard_count && count <= self.shard_count - x);
        assert!(y <= self.shard_count && count <= self.shard_count - y);
        x *= self.shard_chunk_count;
        y *= self.shard_chunk_count;
        count *= self.shard_chunk_count;
        if x < y {
            let (head, tail) = self.data.split_at_mut(y);
            (&mut head[x..x + count], &mut tail[..count])
        } else {
            let (head, tail) = self.data.split_at_mut(x);
            (&mut tail[..count], &mut head[y..y + count])
        }
    }
}

pub fn xor_shard(xs: &mut Shard, ys: &Shard) {
    assert!(xs.len() == ys.len());
    let mut i = 0;
    while i < xs.len() {
        let mut j = 0;
        while j < 4 {
            xs[i][j] ^= ys[i][j];
            j += 1;
        }
        i += 1;
    }
}

pub fn xor_range(data: &mut ShardsRefMut<'_>, x: usize, y: usize, count: usize) {
    let (xs, ys) = data.flat2_mut(x, y, count);
    xor_shard(xs, ys);
}

pub trait ShardXor {
    fn shard_count(&self) -> usize;
    fn xor_within(&mut self, x: usize, y: usize, count: usize);
}

pub trait Butterflies {
    fn xor(&mut self, x: usize, y: usize);
    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: u16);
}

pub trait Quads: Butterflies {
    fn fft_quad(&mut self, pos: usize, dist: usize, log_m: u16);
}

impl ShardXor for ShardsRefMut<'_> {
    fn shard_count(&self) -> usize {
        self.shard_count
    }
    fn xor_within(&mut self, x: usize, y: usize, count: usize) {
        xor_range(self, x, y, count);
    }
}

pub fn fft_two_layers<S: Butterflies>(s: &mut S, pos: usize, dist: usize, log_m: u16) {
    s.fft_butterfly(pos, pos + dist * 2, log_m);
    s.fft_butterfly(pos + dist, pos + dist * 3, log_m);
    s.xor(pos, pos + dist);
}

pub fn fft<S: Quads>(s: &mut S, pos: usize, size: usize) {
    let mut dist = size / 4;
    while dist > 0 {
        let mut r = 0;
        while r < size {
            s.fft_quad(pos + r, dist, 1);
            r += dist * 4;
        }
        dist /= 4;
    }
}

pub fn butterfly(lut: &[u8; 4], x: &mut Shard, y: &mut Shard) {
    xor_shard(y, x);
    x[0][0] ^= lut[0];
}

pub struct ScalarShards<'a> {
    shards: ShardsRefMut<'a>,
    mul16: &'static [[u8; 4]; 4],
}

impl ShardXor for ScalarShards<'_> {
    fn shard_count(&self) -> usize {
        self.shards.shard_count()
    }
    fn xor_within(&mut self, x: usize, y: usize, count: usize) {
        self.shards.xor_within(x, y, count);
    }
}

impl Butterflies for ScalarShards<'_> {
    fn xor(&mut self, x: usize, y: usize) {
        self.shards.xor_within(x, y, 1);
    }
    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: u16) {
        let (x, y) = self.shards.dist2_mut(x, y - x);
        butterfly(&self.mul16[log_m as usize], x, y);
    }
}

pub struct ScalarQuad<'a> {
    s0: &'a mut Shard,
    s1: &'a mut Shard,
    s2: &'a mut Shard,
    s3: &'a mut Shard,
    mul16: &'static [[u8; 4]; 4],
}

impl ScalarQuad<'_> {
    fn pair(&mut self, x: usize, y: usize) -> (&mut Shard, &mut Shard) {
        match (x, y) {
            (0, 1) => (&mut *self.s0, &mut *self.s1),
            (0, 2) => (&mut *self.s0, &mut *self.s2),
            (1, 3) => (&mut *self.s1, &mut *self.s3),
            (2, 3) => (&mut *self.s2, &mut *self.s3),
            _ => panic!(),
        }
    }
}

impl Butterflies for ScalarQuad<'_> {
    fn xor(&mut self, x: usize, y: usize) {
        let (x, y) = self.pair(x, y);
        xor_shard(x, y);
    }
    fn fft_butterfly(&mut self, x: usize, y: usize, log_m: u16) {
        let lut = &self.mul16[log_m as usize];
        let (x, y) = self.pair(x, y);
        butterfly(lut, x, y);
    }
}

impl Quads for ScalarShards<'_> {
    fn fft_quad(&mut self, pos: usize, dist: usize, log_m: u16) {
        let (s0, s1, s2, s3) = self.shards.dist4_mut(pos, dist);
        let mut quad = ScalarQuad { s0, s1, s2, s3, mul16: self.mul16 };
        fft_two_layers(&mut quad, 0, 1, log_m);
    }
}

pub trait Engine {
    fn fft(&self, data: &mut ShardsRefMut<'_>, pos: usize, size: usize);
}

pub struct Scalar {
    mul16: &'static [[u8; 4]; 4],
}

impl Scalar {
    pub fn new_for_test(mul16: &'static [[u8; 4]; 4]) -> Self {
        Self { mul16 }
    }
}

impl Engine for Scalar {
    fn fft(&self, data: &mut ShardsRefMut<'_>, pos: usize, size: usize) {
        let mut shards = ScalarShards { shards: data.reborrow(), mul16: self.mul16 };
        fft(&mut shards, pos, size);
    }
}

pub fn run<E: Engine>(e: &E, data: &mut [Chunk], n: usize) {
    let mut shards = ShardsRefMut::new(n, 1, data);
    e.fft(&mut shards, 0, n);
    let (mut lo, _hi) = shards.split_at_mut(n / 2);
    e.fft(&mut lo, 0, n / 2);
}

pub fn run2(mul16: &'static [[u8; 4]; 4], data: &mut [Chunk], n: usize) {
    let mut shards = ShardsRefMut::new(n, 1, data);
    let mut ss = ScalarShards { shards: shards.reborrow(), mul16 };
    fft_two_layers(&mut ss, 0, 1, 2);
    ss.xor_within(0, n / 2, 2);
    let k = ss.shard_count();
    fft(&mut ss, 0, k);
    shards.dist2_mut(1, 2).0[0][3] = 7;
}
