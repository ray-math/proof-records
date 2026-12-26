import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange781Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange781Table : List Erdos1011PriceWitness := [
  ⟨781, 1, 8, 6, 42⟩,
  ⟨781, 4, 8, 6, 44⟩,
  ⟨781, 5, 8, 8, 68⟩,
  ⟨781, 8, 8, 8, 44⟩,
  ⟨781, 9, 8, 8, 68⟩,
  ⟨781, 256, 8, 8, 44⟩,
  ⟨781, 257, 8, 8, 68⟩,
  ⟨781, 260, 8, 8, 70⟩,
  ⟨781, 261, 8, 10, 80⟩,
  ⟨781, 264, 8, 10, 70⟩,
  ⟨781, 265, 8, 10, 80⟩,
  ⟨781, 512, 8, 8, 44⟩,
  ⟨781, 513, 8, 8, 68⟩,
  ⟨781, 516, 8, 8, 70⟩,
  ⟨781, 517, 8, 10, 80⟩,
  ⟨781, 520, 8, 10, 70⟩,
  ⟨781, 521, 8, 10, 80⟩,
  ⟨781, 768, 6, 10, 64⟩,
  ⟨781, 769, 6, 10, 74⟩,
  ⟨781, 772, 6, 10, 74⟩,
  ⟨781, 773, 6, 10, 76⟩,
  ⟨781, 776, 6, 10, 74⟩,
  ⟨781, 777, 6, 10, 74⟩,
  ⟨782, 2, 8, 6, 40⟩,
  ⟨782, 4, 8, 8, 40⟩,
  ⟨782, 8, 8, 6, 40⟩,
  ⟨782, 10, 8, 8, 64⟩,
  ⟨782, 256, 8, 8, 40⟩,
  ⟨782, 258, 8, 8, 66⟩,
  ⟨782, 260, 6, 10, 66⟩,
  ⟨782, 264, 8, 8, 66⟩,
  ⟨782, 266, 6, 10, 78⟩,
  ⟨782, 512, 8, 8, 40⟩,
  ⟨782, 514, 8, 8, 66⟩,
  ⟨782, 516, 6, 10, 66⟩,
  ⟨782, 520, 8, 8, 66⟩,
  ⟨782, 522, 6, 10, 78⟩,
  ⟨782, 768, 6, 10, 66⟩,
  ⟨782, 770, 6, 10, 76⟩,
  ⟨782, 772, 6, 10, 76⟩,
  ⟨782, 776, 6, 10, 76⟩,
  ⟨782, 778, 6, 10, 78⟩,
  ⟨783, 1, 6, 6, 44⟩,
  ⟨783, 2, 6, 6, 44⟩,
  ⟨783, 4, 6, 6, 44⟩,
  ⟨783, 5, 6, 8, 70⟩,
  ⟨783, 8, 6, 6, 44⟩,
  ⟨783, 9, 6, 6, 70⟩,
  ⟨783, 10, 6, 8, 70⟩,
  ⟨783, 256, 6, 6, 44⟩,
  ⟨783, 257, 6, 8, 70⟩,
  ⟨783, 258, 6, 8, 70⟩,
  ⟨783, 260, 6, 8, 70⟩,
  ⟨783, 261, 6, 8, 88⟩,
  ⟨783, 264, 6, 8, 70⟩,
  ⟨783, 265, 6, 8, 86⟩,
  ⟨783, 266, 6, 8, 88⟩,
  ⟨783, 512, 6, 6, 44⟩,
  ⟨783, 513, 6, 8, 70⟩,
  ⟨783, 514, 6, 8, 70⟩,
  ⟨783, 516, 6, 8, 70⟩,
  ⟨783, 517, 6, 8, 88⟩,
  ⟨783, 520, 6, 8, 70⟩,
  ⟨783, 521, 6, 8, 86⟩,
  ⟨783, 522, 6, 8, 88⟩,
  ⟨783, 768, 6, 8, 70⟩,
  ⟨783, 769, 6, 8, 88⟩,
  ⟨783, 770, 4, 10, 88⟩,
  ⟨783, 772, 4, 10, 88⟩,
  ⟨783, 773, 4, 10, 94⟩,
  ⟨783, 776, 6, 8, 88⟩,
  ⟨783, 777, 6, 10, 94⟩,
  ⟨783, 778, 4, 10, 94⟩,
  ⟨784, 16, 10, 8, 28⟩,
  ⟨784, 256, 10, 10, 30⟩,
  ⟨784, 272, 10, 10, 40⟩,
  ⟨784, 512, 10, 10, 30⟩,
  ⟨784, 528, 10, 10, 40⟩,
  ⟨784, 768, 8, 12, 40⟩,
  ⟨784, 784, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange781Keys : erdos1011PriceS10A6L7EdgeRange781Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange781Domain 781 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange781Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange781Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange781 {R J : Nat}
    (hR : 781 ≤ R ∧ R < 785) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange781Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange781Keys erdos1011PriceS10A6L7EdgeRange781Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange781
