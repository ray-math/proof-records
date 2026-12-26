import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range310Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 10, 8, 50⟩,
  ⟨310, 4, 10, 8, 50⟩,
  ⟨310, 16, 10, 6, 48⟩,
  ⟨310, 18, 10, 8, 80⟩,
  ⟨310, 20, 10, 8, 80⟩,
  ⟨310, 32, 10, 10, 50⟩,
  ⟨310, 34, 8, 10, 80⟩,
  ⟨310, 36, 8, 10, 80⟩,
  ⟨310, 48, 10, 10, 80⟩,
  ⟨310, 50, 8, 10, 90⟩,
  ⟨310, 52, 8, 10, 90⟩,
  ⟨310, 256, 10, 10, 50⟩,
  ⟨310, 258, 8, 10, 80⟩,
  ⟨310, 260, 8, 10, 80⟩,
  ⟨310, 272, 10, 10, 80⟩,
  ⟨310, 274, 8, 10, 90⟩,
  ⟨310, 276, 8, 10, 90⟩,
  ⟨310, 288, 8, 10, 72⟩,
  ⟨310, 290, 6, 10, 80⟩,
  ⟨310, 292, 6, 10, 80⟩,
  ⟨310, 304, 8, 10, 82⟩,
  ⟨310, 306, 8, 10, 74⟩,
  ⟨310, 308, 8, 10, 74⟩,
  ⟨311, 1, 8, 8, 56⟩,
  ⟨311, 2, 8, 8, 56⟩,
  ⟨311, 4, 8, 6, 56⟩,
  ⟨311, 5, 8, 8, 90⟩,
  ⟨311, 16, 8, 6, 56⟩,
  ⟨311, 18, 8, 8, 90⟩,
  ⟨311, 20, 8, 8, 90⟩,
  ⟨311, 32, 8, 8, 56⟩,
  ⟨311, 33, 8, 10, 88⟩,
  ⟨311, 34, 8, 10, 88⟩,
  ⟨311, 36, 8, 8, 90⟩,
  ⟨311, 37, 8, 10, 106⟩,
  ⟨311, 48, 8, 8, 90⟩,
  ⟨311, 50, 8, 10, 106⟩,
  ⟨311, 52, 8, 10, 108⟩,
  ⟨311, 256, 8, 8, 56⟩,
  ⟨311, 257, 8, 10, 88⟩,
  ⟨311, 258, 8, 10, 88⟩,
  ⟨311, 260, 8, 8, 90⟩,
  ⟨311, 261, 8, 10, 106⟩,
  ⟨311, 272, 8, 8, 90⟩,
  ⟨311, 274, 8, 10, 106⟩,
  ⟨311, 276, 8, 10, 108⟩,
  ⟨311, 288, 8, 10, 88⟩,
  ⟨311, 289, 6, 10, 100⟩,
  ⟨311, 290, 6, 10, 100⟩,
  ⟨311, 292, 8, 10, 106⟩,
  ⟨311, 293, 6, 10, 102⟩,
  ⟨311, 304, 8, 10, 106⟩,
  ⟨311, 306, 6, 10, 102⟩,
  ⟨311, 308, 8, 10, 108⟩,
  ⟨312, 8, 10, 10, 40⟩,
  ⟨312, 16, 10, 10, 40⟩,
  ⟨312, 32, 10, 10, 40⟩,
  ⟨312, 40, 10, 10, 60⟩,
  ⟨312, 48, 10, 10, 60⟩,
  ⟨312, 256, 10, 10, 40⟩,
  ⟨312, 264, 10, 10, 60⟩,
  ⟨312, 272, 10, 10, 60⟩,
  ⟨312, 288, 8, 10, 60⟩,
  ⟨312, 296, 8, 10, 58⟩,
  ⟨312, 304, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range310Keys : erdos1011PriceS10A5L5Range310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range310Domain 310 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range310Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 313) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range310Keys erdos1011PriceS10A5L5Range310Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range310
