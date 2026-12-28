import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange915Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange915Table : List Erdos1011PriceWitness := [
  ⟨915, 1, 6, 6, 36⟩,
  ⟨915, 2, 6, 6, 36⟩,
  ⟨915, 16, 6, 4, 36⟩,
  ⟨915, 17, 6, 6, 60⟩,
  ⟨915, 18, 6, 6, 60⟩,
  ⟨915, 128, 6, 6, 36⟩,
  ⟨915, 129, 6, 6, 64⟩,
  ⟨915, 130, 6, 6, 64⟩,
  ⟨915, 144, 6, 6, 62⟩,
  ⟨915, 145, 6, 8, 78⟩,
  ⟨915, 146, 6, 8, 78⟩,
  ⟨915, 256, 6, 6, 36⟩,
  ⟨915, 257, 6, 6, 64⟩,
  ⟨915, 258, 6, 6, 64⟩,
  ⟨915, 272, 6, 6, 62⟩,
  ⟨915, 273, 6, 8, 78⟩,
  ⟨915, 274, 6, 8, 78⟩,
  ⟨915, 384, 6, 8, 64⟩,
  ⟨915, 385, 4, 8, 78⟩,
  ⟨915, 386, 4, 8, 78⟩,
  ⟨915, 400, 4, 8, 78⟩,
  ⟨915, 401, 4, 8, 84⟩,
  ⟨915, 402, 4, 8, 84⟩,
  ⟨915, 512, 6, 6, 36⟩,
  ⟨915, 513, 6, 6, 64⟩,
  ⟨915, 514, 6, 6, 64⟩,
  ⟨915, 528, 6, 6, 62⟩,
  ⟨915, 529, 6, 8, 78⟩,
  ⟨915, 530, 6, 8, 78⟩,
  ⟨915, 640, 6, 8, 64⟩,
  ⟨915, 641, 4, 8, 78⟩,
  ⟨915, 642, 4, 8, 78⟩,
  ⟨915, 656, 4, 8, 78⟩,
  ⟨915, 657, 4, 8, 84⟩,
  ⟨915, 658, 4, 8, 84⟩,
  ⟨915, 768, 6, 8, 64⟩,
  ⟨915, 769, 4, 8, 78⟩,
  ⟨915, 770, 4, 8, 78⟩,
  ⟨915, 784, 4, 8, 78⟩,
  ⟨915, 785, 4, 8, 84⟩,
  ⟨915, 786, 4, 8, 84⟩,
  ⟨915, 896, 4, 10, 76⟩,
  ⟨915, 897, 3, 10, 82⟩,
  ⟨915, 898, 3, 10, 82⟩,
  ⟨915, 912, 4, 10, 82⟩,
  ⟨915, 913, 2, 10, 82⟩,
  ⟨915, 914, 2, 10, 82⟩,
  ⟨916, 4, 8, 4, 38⟩,
  ⟨916, 16, 8, 4, 38⟩,
  ⟨916, 20, 8, 6, 60⟩,
  ⟨916, 128, 8, 8, 40⟩,
  ⟨916, 132, 6, 8, 64⟩,
  ⟨916, 144, 6, 8, 64⟩,
  ⟨916, 148, 6, 8, 72⟩,
  ⟨916, 256, 8, 8, 40⟩,
  ⟨916, 260, 6, 8, 64⟩,
  ⟨916, 272, 6, 8, 64⟩,
  ⟨916, 276, 6, 8, 72⟩,
  ⟨916, 384, 6, 10, 62⟩,
  ⟨916, 388, 6, 10, 72⟩,
  ⟨916, 400, 6, 10, 72⟩,
  ⟨916, 404, 6, 10, 70⟩,
  ⟨916, 512, 8, 8, 40⟩,
  ⟨916, 516, 6, 8, 64⟩,
  ⟨916, 528, 6, 8, 64⟩,
  ⟨916, 532, 6, 8, 72⟩,
  ⟨916, 640, 6, 10, 62⟩,
  ⟨916, 644, 6, 10, 72⟩,
  ⟨916, 656, 6, 10, 72⟩,
  ⟨916, 660, 6, 10, 70⟩,
  ⟨916, 768, 6, 10, 62⟩,
  ⟨916, 772, 6, 10, 72⟩,
  ⟨916, 784, 6, 10, 72⟩,
  ⟨916, 788, 6, 10, 70⟩,
  ⟨916, 896, 4, 10, 64⟩,
  ⟨916, 900, 2, 10, 66⟩,
  ⟨916, 912, 2, 10, 66⟩,
  ⟨916, 916, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange915Keys : erdos1011PriceS10A6L7EdgeRange915Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange915Domain 915 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange915Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange915Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange915 {R J : Nat}
    (hR : 915 ≤ R ∧ R < 917) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange915Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange915Keys erdos1011PriceS10A6L7EdgeRange915Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange915
