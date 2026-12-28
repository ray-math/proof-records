import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range307Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range307Table : List Erdos1011PriceWitness := [
  ⟨307, 1, 6, 6, 30⟩,
  ⟨307, 2, 6, 6, 30⟩,
  ⟨307, 16, 6, 6, 30⟩,
  ⟨307, 17, 4, 6, 52⟩,
  ⟨307, 18, 6, 6, 48⟩,
  ⟨307, 32, 6, 6, 30⟩,
  ⟨307, 33, 4, 6, 52⟩,
  ⟨307, 34, 6, 6, 50⟩,
  ⟨307, 256, 6, 6, 30⟩,
  ⟨307, 258, 6, 6, 50⟩,
  ⟨307, 272, 6, 6, 50⟩,
  ⟨307, 274, 4, 6, 60⟩,
  ⟨307, 288, 6, 6, 48⟩,
  ⟨307, 290, 4, 6, 60⟩,
  ⟨308, 4, 6, 6, 30⟩,
  ⟨308, 16, 6, 6, 30⟩,
  ⟨308, 20, 6, 6, 46⟩,
  ⟨308, 32, 6, 8, 28⟩,
  ⟨308, 36, 6, 8, 42⟩,
  ⟨308, 256, 6, 6, 30⟩,
  ⟨308, 260, 6, 6, 42⟩,
  ⟨308, 272, 6, 6, 44⟩,
  ⟨308, 276, 6, 8, 46⟩,
  ⟨308, 288, 6, 8, 40⟩,
  ⟨308, 292, 6, 8, 42⟩,
  ⟨309, 1, 6, 6, 34⟩,
  ⟨309, 4, 6, 4, 32⟩,
  ⟨309, 5, 6, 6, 52⟩,
  ⟨309, 16, 6, 6, 34⟩,
  ⟨309, 17, 6, 6, 52⟩,
  ⟨309, 20, 6, 6, 52⟩,
  ⟨309, 21, 6, 6, 62⟩,
  ⟨309, 32, 6, 6, 34⟩,
  ⟨309, 33, 4, 6, 54⟩,
  ⟨309, 36, 6, 6, 52⟩,
  ⟨309, 37, 4, 6, 62⟩,
  ⟨309, 256, 6, 6, 34⟩,
  ⟨309, 260, 6, 6, 52⟩,
  ⟨309, 272, 4, 6, 54⟩,
  ⟨309, 276, 4, 6, 62⟩,
  ⟨309, 288, 4, 8, 48⟩,
  ⟨309, 292, 4, 6, 56⟩,
  ⟨310, 2, 6, 6, 32⟩,
  ⟨310, 4, 6, 6, 32⟩,
  ⟨310, 16, 6, 6, 32⟩,
  ⟨310, 18, 6, 6, 50⟩,
  ⟨310, 20, 6, 6, 54⟩,
  ⟨310, 32, 6, 6, 32⟩,
  ⟨310, 34, 4, 6, 50⟩,
  ⟨310, 36, 4, 6, 50⟩,
  ⟨310, 256, 6, 4, 32⟩,
  ⟨310, 258, 6, 6, 52⟩,
  ⟨310, 260, 6, 6, 50⟩,
  ⟨310, 272, 6, 6, 50⟩,
  ⟨310, 274, 4, 6, 60⟩,
  ⟨310, 276, 4, 6, 62⟩,
  ⟨310, 288, 4, 6, 50⟩,
  ⟨310, 290, 4, 8, 56⟩,
  ⟨310, 292, 4, 6, 54⟩]

theorem erdos1011PriceS9A4L9Range307Keys : erdos1011PriceS9A4L9Range307Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range307Domain 307 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range307Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range307Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range307 {R J : Nat}
    (hR : 307 ≤ R ∧ R < 311) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range307Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range307Keys erdos1011PriceS9A4L9Range307Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range307
