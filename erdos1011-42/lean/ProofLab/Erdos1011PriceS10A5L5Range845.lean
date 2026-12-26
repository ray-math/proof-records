import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range845Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range845Table : List Erdos1011PriceWitness := [
  ⟨845, 1, 8, 4, 52⟩,
  ⟨845, 4, 8, 6, 54⟩,
  ⟨845, 5, 8, 6, 86⟩,
  ⟨845, 8, 8, 6, 54⟩,
  ⟨845, 9, 8, 6, 86⟩,
  ⟨845, 64, 8, 8, 54⟩,
  ⟨845, 65, 8, 8, 86⟩,
  ⟨845, 68, 8, 8, 88⟩,
  ⟨845, 69, 8, 8, 106⟩,
  ⟨845, 72, 8, 8, 88⟩,
  ⟨845, 73, 8, 8, 106⟩,
  ⟨845, 256, 8, 8, 54⟩,
  ⟨845, 257, 8, 8, 86⟩,
  ⟨845, 260, 8, 8, 88⟩,
  ⟨845, 261, 8, 8, 106⟩,
  ⟨845, 264, 8, 8, 88⟩,
  ⟨845, 265, 8, 8, 106⟩,
  ⟨845, 320, 6, 10, 84⟩,
  ⟨845, 321, 6, 10, 100⟩,
  ⟨845, 324, 6, 10, 98⟩,
  ⟨845, 325, 6, 10, 102⟩,
  ⟨845, 328, 6, 10, 98⟩,
  ⟨845, 329, 6, 10, 102⟩,
  ⟨845, 512, 8, 8, 54⟩,
  ⟨845, 513, 8, 8, 86⟩,
  ⟨845, 516, 8, 8, 88⟩,
  ⟨845, 517, 8, 8, 106⟩,
  ⟨845, 520, 8, 8, 88⟩,
  ⟨845, 521, 8, 8, 106⟩,
  ⟨845, 576, 6, 10, 84⟩,
  ⟨845, 577, 6, 10, 100⟩,
  ⟨845, 580, 6, 10, 98⟩,
  ⟨845, 581, 6, 10, 102⟩,
  ⟨845, 584, 6, 10, 98⟩,
  ⟨845, 585, 6, 10, 102⟩,
  ⟨845, 768, 6, 10, 84⟩,
  ⟨845, 769, 6, 10, 100⟩,
  ⟨845, 772, 6, 10, 98⟩,
  ⟨845, 773, 6, 10, 102⟩,
  ⟨845, 776, 6, 10, 98⟩,
  ⟨845, 777, 6, 10, 102⟩,
  ⟨845, 832, 4, 10, 88⟩,
  ⟨845, 833, 4, 10, 92⟩,
  ⟨845, 836, 4, 10, 84⟩,
  ⟨845, 837, 4, 10, 80⟩,
  ⟨845, 840, 4, 10, 84⟩,
  ⟨845, 841, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range845Keys : erdos1011PriceS10A5L5Range845Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range845Domain 845 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range845Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range845Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range845 {R J : Nat}
    (hR : 845 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range845Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range845Keys erdos1011PriceS10A5L5Range845Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range845
