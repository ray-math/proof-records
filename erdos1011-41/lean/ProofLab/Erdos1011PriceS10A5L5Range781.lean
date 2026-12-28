import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range781Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range781Table : List Erdos1011PriceWitness := [
  ⟨781, 1, 10, 6, 48⟩,
  ⟨781, 4, 10, 8, 50⟩,
  ⟨781, 5, 10, 8, 80⟩,
  ⟨781, 8, 10, 8, 50⟩,
  ⟨781, 9, 10, 8, 80⟩,
  ⟨781, 256, 10, 10, 50⟩,
  ⟨781, 257, 10, 10, 80⟩,
  ⟨781, 260, 8, 10, 80⟩,
  ⟨781, 261, 8, 10, 90⟩,
  ⟨781, 264, 8, 10, 80⟩,
  ⟨781, 265, 8, 10, 90⟩,
  ⟨781, 512, 10, 10, 50⟩,
  ⟨781, 513, 10, 10, 80⟩,
  ⟨781, 516, 8, 10, 80⟩,
  ⟨781, 517, 8, 10, 90⟩,
  ⟨781, 520, 8, 10, 80⟩,
  ⟨781, 521, 8, 10, 90⟩,
  ⟨781, 768, 8, 10, 72⟩,
  ⟨781, 769, 8, 10, 82⟩,
  ⟨781, 772, 6, 10, 80⟩,
  ⟨781, 773, 8, 10, 74⟩,
  ⟨781, 776, 6, 10, 80⟩,
  ⟨781, 777, 8, 10, 74⟩,
  ⟨782, 2, 10, 8, 50⟩,
  ⟨782, 4, 10, 10, 50⟩,
  ⟨782, 8, 10, 8, 50⟩,
  ⟨782, 10, 8, 10, 80⟩,
  ⟨782, 256, 10, 10, 50⟩,
  ⟨782, 258, 8, 10, 78⟩,
  ⟨782, 260, 8, 10, 76⟩,
  ⟨782, 264, 8, 10, 78⟩,
  ⟨782, 266, 8, 10, 86⟩,
  ⟨782, 512, 10, 10, 50⟩,
  ⟨782, 514, 8, 10, 78⟩,
  ⟨782, 516, 8, 10, 76⟩,
  ⟨782, 520, 8, 10, 78⟩,
  ⟨782, 522, 8, 10, 86⟩,
  ⟨782, 768, 8, 10, 76⟩,
  ⟨782, 770, 8, 10, 84⟩,
  ⟨782, 772, 8, 10, 82⟩,
  ⟨782, 776, 8, 10, 84⟩,
  ⟨782, 778, 8, 10, 76⟩,
  ⟨783, 1, 8, 6, 56⟩,
  ⟨783, 2, 8, 8, 56⟩,
  ⟨783, 4, 8, 8, 56⟩,
  ⟨783, 5, 8, 8, 90⟩,
  ⟨783, 8, 8, 6, 56⟩,
  ⟨783, 9, 8, 8, 90⟩,
  ⟨783, 10, 8, 8, 90⟩,
  ⟨783, 256, 8, 8, 56⟩,
  ⟨783, 257, 8, 8, 90⟩,
  ⟨783, 258, 8, 10, 88⟩,
  ⟨783, 260, 8, 10, 88⟩,
  ⟨783, 261, 8, 10, 106⟩,
  ⟨783, 264, 8, 8, 90⟩,
  ⟨783, 265, 8, 10, 108⟩,
  ⟨783, 266, 8, 10, 106⟩,
  ⟨783, 512, 8, 8, 56⟩,
  ⟨783, 513, 8, 8, 90⟩,
  ⟨783, 514, 8, 10, 88⟩,
  ⟨783, 516, 8, 10, 88⟩,
  ⟨783, 517, 8, 10, 106⟩,
  ⟨783, 520, 8, 8, 90⟩,
  ⟨783, 521, 8, 10, 108⟩,
  ⟨783, 522, 8, 10, 106⟩,
  ⟨783, 768, 8, 10, 88⟩,
  ⟨783, 769, 8, 10, 106⟩,
  ⟨783, 770, 6, 10, 100⟩,
  ⟨783, 772, 6, 10, 100⟩,
  ⟨783, 773, 6, 10, 102⟩,
  ⟨783, 776, 8, 10, 106⟩,
  ⟨783, 777, 8, 10, 108⟩,
  ⟨783, 778, 6, 10, 102⟩,
  ⟨784, 16, 10, 10, 30⟩,
  ⟨784, 256, 10, 10, 30⟩,
  ⟨784, 272, 10, 10, 40⟩,
  ⟨784, 512, 10, 10, 30⟩,
  ⟨784, 528, 10, 10, 40⟩,
  ⟨784, 768, 8, 10, 40⟩,
  ⟨784, 784, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range781Keys : erdos1011PriceS10A5L5Range781Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range781Domain 781 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range781Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range781Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range781 {R J : Nat}
    (hR : 781 ≤ R ∧ R < 785) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range781Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range781Keys erdos1011PriceS10A5L5Range781Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range781
