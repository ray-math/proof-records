import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range310Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 8, 6, 40⟩,
  ⟨310, 4, 8, 6, 40⟩,
  ⟨310, 16, 8, 4, 38⟩,
  ⟨310, 18, 8, 6, 64⟩,
  ⟨310, 20, 8, 6, 64⟩,
  ⟨310, 32, 8, 8, 40⟩,
  ⟨310, 34, 6, 8, 62⟩,
  ⟨310, 36, 6, 8, 62⟩,
  ⟨310, 48, 6, 8, 64⟩,
  ⟨310, 50, 6, 8, 70⟩,
  ⟨310, 52, 6, 8, 70⟩,
  ⟨310, 256, 8, 8, 40⟩,
  ⟨310, 258, 6, 8, 62⟩,
  ⟨310, 260, 6, 8, 62⟩,
  ⟨310, 272, 6, 8, 64⟩,
  ⟨310, 274, 6, 8, 70⟩,
  ⟨310, 276, 6, 8, 70⟩,
  ⟨310, 288, 6, 8, 56⟩,
  ⟨310, 290, 4, 8, 60⟩,
  ⟨310, 292, 4, 8, 60⟩,
  ⟨310, 304, 6, 8, 64⟩,
  ⟨310, 306, 4, 8, 58⟩,
  ⟨310, 308, 4, 8, 58⟩,
  ⟨311, 1, 6, 6, 44⟩,
  ⟨311, 2, 6, 6, 44⟩,
  ⟨311, 4, 6, 4, 44⟩,
  ⟨311, 5, 6, 6, 70⟩,
  ⟨311, 16, 6, 4, 44⟩,
  ⟨311, 18, 6, 6, 70⟩,
  ⟨311, 20, 6, 6, 70⟩,
  ⟨311, 32, 6, 6, 44⟩,
  ⟨311, 33, 6, 8, 68⟩,
  ⟨311, 34, 6, 8, 68⟩,
  ⟨311, 36, 6, 6, 70⟩,
  ⟨311, 37, 4, 8, 82⟩,
  ⟨311, 48, 6, 6, 70⟩,
  ⟨311, 50, 4, 8, 82⟩,
  ⟨311, 52, 6, 8, 84⟩,
  ⟨311, 256, 6, 6, 44⟩,
  ⟨311, 257, 6, 8, 68⟩,
  ⟨311, 258, 6, 8, 68⟩,
  ⟨311, 260, 6, 6, 70⟩,
  ⟨311, 261, 4, 8, 82⟩,
  ⟨311, 272, 6, 6, 70⟩,
  ⟨311, 274, 4, 8, 82⟩,
  ⟨311, 276, 6, 8, 84⟩,
  ⟨311, 288, 6, 8, 68⟩,
  ⟨311, 289, 4, 8, 74⟩,
  ⟨311, 290, 4, 8, 74⟩,
  ⟨311, 292, 4, 8, 82⟩,
  ⟨311, 293, 4, 8, 76⟩,
  ⟨311, 304, 4, 8, 82⟩,
  ⟨311, 306, 4, 8, 76⟩,
  ⟨311, 308, 4, 8, 84⟩,
  ⟨312, 8, 8, 8, 32⟩,
  ⟨312, 16, 8, 8, 32⟩,
  ⟨312, 32, 8, 8, 32⟩,
  ⟨312, 40, 8, 8, 48⟩,
  ⟨312, 48, 8, 8, 48⟩,
  ⟨312, 256, 8, 8, 32⟩,
  ⟨312, 264, 8, 8, 48⟩,
  ⟨312, 272, 8, 8, 48⟩,
  ⟨312, 288, 6, 8, 48⟩,
  ⟨312, 296, 6, 8, 46⟩,
  ⟨312, 304, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L5Range310Keys : erdos1011PriceS9A4L5Range310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range310Domain 310 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range310Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 313) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range310Keys erdos1011PriceS9A4L5Range310Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range310
