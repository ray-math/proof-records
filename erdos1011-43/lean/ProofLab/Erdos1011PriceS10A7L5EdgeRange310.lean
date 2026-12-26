import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange310Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange310Table : List Erdos1011PriceWitness := [
  ⟨310, 2, 10, 8, 54⟩,
  ⟨310, 4, 10, 8, 54⟩,
  ⟨310, 16, 10, 6, 52⟩,
  ⟨310, 18, 10, 8, 84⟩,
  ⟨310, 20, 10, 8, 84⟩,
  ⟨310, 32, 10, 10, 54⟩,
  ⟨310, 34, 10, 10, 86⟩,
  ⟨310, 36, 10, 10, 86⟩,
  ⟨310, 48, 10, 10, 84⟩,
  ⟨310, 50, 10, 10, 98⟩,
  ⟨310, 52, 10, 10, 98⟩,
  ⟨310, 256, 10, 10, 54⟩,
  ⟨310, 258, 10, 10, 86⟩,
  ⟨310, 260, 10, 10, 86⟩,
  ⟨310, 272, 10, 10, 84⟩,
  ⟨310, 274, 10, 10, 98⟩,
  ⟨310, 276, 10, 10, 98⟩,
  ⟨310, 288, 8, 12, 78⟩,
  ⟨310, 290, 6, 12, 90⟩,
  ⟨310, 292, 6, 12, 90⟩,
  ⟨310, 304, 8, 12, 90⟩,
  ⟨310, 306, 8, 12, 88⟩,
  ⟨310, 308, 8, 12, 88⟩,
  ⟨311, 1, 8, 8, 56⟩,
  ⟨311, 2, 8, 8, 56⟩,
  ⟨311, 4, 8, 6, 56⟩,
  ⟨311, 5, 8, 8, 90⟩,
  ⟨311, 16, 8, 6, 56⟩,
  ⟨311, 18, 8, 8, 90⟩,
  ⟨311, 20, 8, 8, 90⟩,
  ⟨311, 32, 8, 8, 56⟩,
  ⟨311, 33, 8, 10, 90⟩,
  ⟨311, 34, 8, 10, 90⟩,
  ⟨311, 36, 8, 8, 90⟩,
  ⟨311, 37, 8, 10, 110⟩,
  ⟨311, 48, 8, 8, 90⟩,
  ⟨311, 50, 8, 10, 110⟩,
  ⟨311, 52, 8, 10, 110⟩,
  ⟨311, 256, 8, 8, 56⟩,
  ⟨311, 257, 8, 10, 90⟩,
  ⟨311, 258, 8, 10, 90⟩,
  ⟨311, 260, 8, 8, 90⟩,
  ⟨311, 261, 8, 10, 110⟩,
  ⟨311, 272, 8, 8, 90⟩,
  ⟨311, 274, 8, 10, 110⟩,
  ⟨311, 276, 8, 10, 110⟩,
  ⟨311, 288, 8, 10, 90⟩,
  ⟨311, 289, 6, 12, 108⟩,
  ⟨311, 290, 6, 12, 108⟩,
  ⟨311, 292, 8, 10, 110⟩,
  ⟨311, 293, 6, 12, 114⟩,
  ⟨311, 304, 8, 10, 110⟩,
  ⟨311, 306, 6, 12, 114⟩,
  ⟨311, 308, 8, 12, 118⟩,
  ⟨312, 8, 10, 10, 44⟩,
  ⟨312, 16, 10, 10, 44⟩,
  ⟨312, 32, 10, 10, 44⟩,
  ⟨312, 40, 10, 12, 66⟩,
  ⟨312, 48, 10, 12, 66⟩,
  ⟨312, 256, 10, 10, 44⟩,
  ⟨312, 264, 10, 12, 66⟩,
  ⟨312, 272, 10, 12, 66⟩,
  ⟨312, 288, 8, 12, 66⟩,
  ⟨312, 296, 8, 12, 70⟩,
  ⟨312, 304, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange310Keys : erdos1011PriceS10A7L5EdgeRange310Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange310Domain 310 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange310Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange310Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange310 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 313) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange310Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange310Keys erdos1011PriceS10A7L5EdgeRange310Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange310
