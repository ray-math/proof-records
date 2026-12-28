import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range310Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 8, 6, 44⟩,
  ⟨310, 4, 8, 6, 44⟩,
  ⟨310, 16, 8, 4, 42⟩,
  ⟨310, 18, 8, 6, 68⟩,
  ⟨310, 20, 8, 6, 68⟩,
  ⟨310, 32, 8, 8, 44⟩,
  ⟨310, 34, 6, 8, 70⟩,
  ⟨310, 36, 6, 8, 70⟩,
  ⟨310, 48, 8, 8, 68⟩,
  ⟨310, 50, 6, 8, 80⟩,
  ⟨310, 52, 6, 8, 80⟩,
  ⟨310, 256, 8, 8, 44⟩,
  ⟨310, 258, 6, 8, 70⟩,
  ⟨310, 260, 6, 8, 70⟩,
  ⟨310, 272, 8, 8, 68⟩,
  ⟨310, 274, 6, 8, 80⟩,
  ⟨310, 276, 6, 8, 80⟩,
  ⟨310, 288, 6, 10, 60⟩,
  ⟨310, 290, 4, 10, 66⟩,
  ⟨310, 292, 4, 10, 66⟩,
  ⟨310, 304, 6, 10, 70⟩,
  ⟨310, 306, 4, 10, 66⟩,
  ⟨310, 308, 4, 10, 66⟩,
  ⟨311, 1, 6, 6, 44⟩,
  ⟨311, 2, 6, 6, 44⟩,
  ⟨311, 4, 6, 4, 44⟩,
  ⟨311, 5, 6, 6, 70⟩,
  ⟨311, 16, 6, 4, 44⟩,
  ⟨311, 18, 6, 6, 70⟩,
  ⟨311, 20, 6, 6, 70⟩,
  ⟨311, 32, 6, 6, 44⟩,
  ⟨311, 33, 6, 8, 70⟩,
  ⟨311, 34, 6, 8, 70⟩,
  ⟨311, 36, 6, 6, 70⟩,
  ⟨311, 37, 5, 8, 86⟩,
  ⟨311, 48, 6, 6, 70⟩,
  ⟨311, 50, 5, 8, 86⟩,
  ⟨311, 52, 6, 8, 86⟩,
  ⟨311, 256, 6, 6, 44⟩,
  ⟨311, 257, 6, 8, 70⟩,
  ⟨311, 258, 6, 8, 70⟩,
  ⟨311, 260, 6, 6, 70⟩,
  ⟨311, 261, 5, 8, 86⟩,
  ⟨311, 272, 6, 6, 70⟩,
  ⟨311, 274, 5, 8, 86⟩,
  ⟨311, 276, 6, 8, 86⟩,
  ⟨311, 288, 6, 8, 70⟩,
  ⟨311, 289, 4, 10, 80⟩,
  ⟨311, 290, 4, 10, 80⟩,
  ⟨311, 292, 4, 8, 86⟩,
  ⟨311, 293, 4, 10, 84⟩,
  ⟨311, 304, 4, 8, 86⟩,
  ⟨311, 306, 4, 10, 84⟩,
  ⟨311, 308, 4, 10, 92⟩,
  ⟨312, 8, 8, 8, 36⟩,
  ⟨312, 16, 8, 8, 36⟩,
  ⟨312, 32, 8, 8, 36⟩,
  ⟨312, 40, 8, 10, 54⟩,
  ⟨312, 48, 8, 10, 54⟩,
  ⟨312, 256, 8, 8, 36⟩,
  ⟨312, 264, 8, 10, 54⟩,
  ⟨312, 272, 8, 10, 54⟩,
  ⟨312, 288, 6, 10, 52⟩,
  ⟨312, 296, 6, 10, 52⟩,
  ⟨312, 304, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L5Range310Keys : erdos1011PriceS9A5L5Range310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range310Domain 310 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range310Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 313) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range310Keys erdos1011PriceS9A5L5Range310Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range310
