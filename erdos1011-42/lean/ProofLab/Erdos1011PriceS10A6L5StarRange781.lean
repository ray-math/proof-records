import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange781Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange781Table : List Erdos1011PriceWitness := [
  ⟨781, 1, 10, 6, 52⟩,
  ⟨781, 4, 10, 8, 54⟩,
  ⟨781, 5, 10, 8, 84⟩,
  ⟨781, 8, 10, 8, 54⟩,
  ⟨781, 9, 10, 8, 84⟩,
  ⟨781, 256, 10, 10, 54⟩,
  ⟨781, 257, 10, 10, 84⟩,
  ⟨781, 260, 10, 10, 86⟩,
  ⟨781, 261, 10, 10, 98⟩,
  ⟨781, 264, 10, 10, 86⟩,
  ⟨781, 265, 10, 10, 98⟩,
  ⟨781, 512, 10, 10, 54⟩,
  ⟨781, 513, 10, 10, 84⟩,
  ⟨781, 516, 10, 10, 86⟩,
  ⟨781, 517, 10, 10, 98⟩,
  ⟨781, 520, 10, 10, 86⟩,
  ⟨781, 521, 10, 10, 98⟩,
  ⟨781, 768, 8, 12, 76⟩,
  ⟨781, 769, 8, 12, 88⟩,
  ⟨781, 772, 6, 12, 86⟩,
  ⟨781, 773, 8, 12, 82⟩,
  ⟨781, 776, 6, 12, 86⟩,
  ⟨781, 777, 8, 12, 82⟩,
  ⟨782, 2, 10, 8, 50⟩,
  ⟨782, 4, 10, 10, 50⟩,
  ⟨782, 8, 10, 8, 50⟩,
  ⟨782, 10, 8, 10, 80⟩,
  ⟨782, 256, 10, 10, 50⟩,
  ⟨782, 258, 8, 10, 80⟩,
  ⟨782, 260, 8, 10, 80⟩,
  ⟨782, 264, 8, 10, 80⟩,
  ⟨782, 266, 8, 10, 92⟩,
  ⟨782, 512, 10, 10, 50⟩,
  ⟨782, 514, 8, 10, 80⟩,
  ⟨782, 516, 8, 10, 80⟩,
  ⟨782, 520, 8, 10, 80⟩,
  ⟨782, 522, 8, 10, 92⟩,
  ⟨782, 768, 8, 10, 80⟩,
  ⟨782, 770, 8, 12, 90⟩,
  ⟨782, 772, 8, 12, 88⟩,
  ⟨782, 776, 8, 12, 90⟩,
  ⟨782, 778, 8, 12, 84⟩,
  ⟨783, 1, 8, 6, 56⟩,
  ⟨783, 2, 8, 8, 56⟩,
  ⟨783, 4, 8, 8, 56⟩,
  ⟨783, 5, 8, 8, 90⟩,
  ⟨783, 8, 8, 6, 56⟩,
  ⟨783, 9, 8, 8, 90⟩,
  ⟨783, 10, 8, 8, 90⟩,
  ⟨783, 256, 8, 8, 56⟩,
  ⟨783, 257, 8, 8, 90⟩,
  ⟨783, 258, 8, 10, 90⟩,
  ⟨783, 260, 8, 10, 90⟩,
  ⟨783, 261, 8, 10, 110⟩,
  ⟨783, 264, 8, 8, 90⟩,
  ⟨783, 265, 8, 10, 110⟩,
  ⟨783, 266, 8, 10, 110⟩,
  ⟨783, 512, 8, 8, 56⟩,
  ⟨783, 513, 8, 8, 90⟩,
  ⟨783, 514, 8, 10, 90⟩,
  ⟨783, 516, 8, 10, 90⟩,
  ⟨783, 517, 8, 10, 110⟩,
  ⟨783, 520, 8, 8, 90⟩,
  ⟨783, 521, 8, 10, 110⟩,
  ⟨783, 522, 8, 10, 110⟩,
  ⟨783, 768, 8, 10, 90⟩,
  ⟨783, 769, 8, 10, 110⟩,
  ⟨783, 770, 6, 12, 106⟩,
  ⟨783, 772, 6, 12, 106⟩,
  ⟨783, 773, 6, 12, 110⟩,
  ⟨783, 776, 8, 10, 110⟩,
  ⟨783, 777, 8, 12, 116⟩,
  ⟨783, 778, 6, 12, 110⟩,
  ⟨784, 16, 10, 10, 42⟩,
  ⟨784, 256, 10, 12, 38⟩,
  ⟨784, 272, 10, 12, 50⟩,
  ⟨784, 512, 10, 12, 38⟩,
  ⟨784, 528, 10, 12, 50⟩,
  ⟨784, 768, 8, 12, 44⟩,
  ⟨784, 784, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L5StarRange781Keys : erdos1011PriceS10A6L5StarRange781Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange781Domain 781 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange781Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange781Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange781 {R J : Nat}
    (hR : 781 ≤ R ∧ R < 785) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange781Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange781Keys erdos1011PriceS10A6L5StarRange781Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange781
