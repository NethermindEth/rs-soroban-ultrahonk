pub fn inverse(&self) -> Self {
    Self(self.0.inv())
}

pub fn is_zero(&self) -> bool {
    *self.0.as_u256() == U256::from_u32(self.0.env(), 0)
}
