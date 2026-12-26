import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange845Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange845Table : List Erdos1011PriceWitness := [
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
  ⟨845, 320, 6, 10, 86⟩,
  ⟨845, 321, 6, 10, 102⟩,
  ⟨845, 324, 6, 10, 102⟩,
  ⟨845, 325, 6, 10, 108⟩,
  ⟨845, 328, 6, 10, 102⟩,
  ⟨845, 329, 6, 10, 108⟩,
  ⟨845, 512, 8, 8, 54⟩,
  ⟨845, 513, 8, 8, 86⟩,
  ⟨845, 516, 8, 8, 88⟩,
  ⟨845, 517, 8, 8, 106⟩,
  ⟨845, 520, 8, 8, 88⟩,
  ⟨845, 521, 8, 8, 106⟩,
  ⟨845, 576, 6, 10, 86⟩,
  ⟨845, 577, 6, 10, 102⟩,
  ⟨845, 580, 6, 10, 102⟩,
  ⟨845, 581, 6, 10, 108⟩,
  ⟨845, 584, 6, 10, 102⟩,
  ⟨845, 585, 6, 10, 108⟩,
  ⟨845, 768, 6, 10, 86⟩,
  ⟨845, 769, 6, 10, 102⟩,
  ⟨845, 772, 6, 10, 102⟩,
  ⟨845, 773, 6, 10, 108⟩,
  ⟨845, 776, 6, 10, 102⟩,
  ⟨845, 777, 6, 10, 108⟩,
  ⟨845, 832, 4, 12, 94⟩,
  ⟨845, 833, 4, 12, 100⟩,
  ⟨845, 836, 4, 12, 92⟩,
  ⟨845, 837, 4, 12, 90⟩,
  ⟨845, 840, 4, 12, 92⟩,
  ⟨845, 841, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange845Keys : erdos1011PriceS10A6L5StarRange845Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange845Domain 845 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange845Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange845Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange845 {R J : Nat}
    (hR : 845 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange845Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange845Keys erdos1011PriceS10A6L5StarRange845Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange845
