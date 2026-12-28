import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range126Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range126Table : List Erdos1011PriceWitness := [
  ⟨126, 2, 8, 6, 56⟩,
  ⟨126, 4, 8, 8, 56⟩,
  ⟨126, 8, 8, 8, 56⟩,
  ⟨126, 10, 8, 8, 90⟩,
  ⟨126, 16, 8, 8, 56⟩,
  ⟨126, 18, 8, 8, 90⟩,
  ⟨126, 20, 8, 10, 88⟩,
  ⟨126, 32, 8, 8, 56⟩,
  ⟨126, 34, 8, 8, 90⟩,
  ⟨126, 36, 8, 10, 88⟩,
  ⟨126, 40, 8, 10, 88⟩,
  ⟨126, 42, 8, 10, 106⟩,
  ⟨126, 64, 8, 6, 56⟩,
  ⟨126, 66, 8, 8, 90⟩,
  ⟨126, 68, 8, 8, 90⟩,
  ⟨126, 72, 8, 8, 90⟩,
  ⟨126, 74, 8, 10, 108⟩,
  ⟨126, 80, 8, 8, 90⟩,
  ⟨126, 82, 8, 10, 108⟩,
  ⟨126, 84, 8, 10, 106⟩,
  ⟨127, 1, 6, 6, 56⟩,
  ⟨127, 2, 6, 6, 56⟩,
  ⟨127, 4, 6, 6, 56⟩,
  ⟨127, 5, 6, 8, 88⟩,
  ⟨127, 8, 6, 6, 56⟩,
  ⟨127, 9, 6, 8, 88⟩,
  ⟨127, 10, 6, 8, 88⟩,
  ⟨127, 16, 6, 6, 56⟩,
  ⟨127, 17, 6, 8, 88⟩,
  ⟨127, 18, 6, 8, 88⟩,
  ⟨127, 20, 6, 8, 88⟩,
  ⟨127, 21, 6, 10, 110⟩,
  ⟨127, 32, 6, 6, 56⟩,
  ⟨127, 33, 6, 8, 88⟩,
  ⟨127, 34, 6, 8, 88⟩,
  ⟨127, 36, 6, 8, 88⟩,
  ⟨127, 37, 6, 10, 110⟩,
  ⟨127, 40, 6, 8, 88⟩,
  ⟨127, 41, 6, 10, 110⟩,
  ⟨127, 42, 6, 10, 110⟩,
  ⟨127, 64, 6, 6, 56⟩,
  ⟨127, 66, 6, 8, 88⟩,
  ⟨127, 68, 6, 8, 88⟩,
  ⟨127, 72, 6, 8, 88⟩,
  ⟨127, 74, 6, 10, 110⟩,
  ⟨127, 80, 6, 8, 88⟩,
  ⟨127, 82, 6, 10, 110⟩,
  ⟨127, 84, 6, 10, 110⟩,
  ⟨128, 128, 0, 10, 10⟩,
  ⟨129, 1, 10, 10, 20⟩,
  ⟨129, 128, 10, 10, 20⟩,
  ⟨129, 129, 0, 10, 20⟩,
  ⟨130, 2, 10, 10, 20⟩,
  ⟨130, 128, 10, 10, 20⟩,
  ⟨130, 130, 0, 10, 20⟩,
  ⟨131, 1, 10, 10, 30⟩,
  ⟨131, 2, 10, 10, 30⟩,
  ⟨131, 128, 10, 10, 30⟩,
  ⟨131, 129, 10, 10, 40⟩,
  ⟨131, 130, 10, 10, 40⟩,
  ⟨132, 4, 10, 10, 20⟩,
  ⟨132, 128, 10, 10, 20⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 10, 8, 30⟩,
  ⟨133, 4, 10, 8, 30⟩,
  ⟨133, 5, 10, 10, 40⟩,
  ⟨133, 128, 8, 10, 30⟩,
  ⟨133, 129, 8, 10, 38⟩,
  ⟨133, 132, 8, 10, 38⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 10, 10, 30⟩,
  ⟨134, 4, 10, 10, 30⟩,
  ⟨134, 128, 10, 10, 30⟩,
  ⟨134, 130, 10, 10, 40⟩,
  ⟨134, 132, 10, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range126Keys : erdos1011PriceS10A5L7Range126Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range126Domain 126 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range126Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range126Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range126 {R J : Nat}
    (hR : 126 ≤ R ∧ R < 135) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range126Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range126Keys erdos1011PriceS10A5L7Range126Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range126
