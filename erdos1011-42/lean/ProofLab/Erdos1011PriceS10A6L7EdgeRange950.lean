import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange950Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange950Table : List Erdos1011PriceWitness := [
  ⟨950, 2, 6, 4, 42⟩,
  ⟨950, 4, 6, 4, 40⟩,
  ⟨950, 16, 6, 4, 40⟩,
  ⟨950, 18, 4, 4, 66⟩,
  ⟨950, 20, 4, 4, 68⟩,
  ⟨950, 32, 6, 4, 42⟩,
  ⟨950, 34, 4, 6, 64⟩,
  ⟨950, 36, 4, 4, 66⟩,
  ⟨950, 128, 4, 6, 42⟩,
  ⟨950, 130, 4, 6, 64⟩,
  ⟨950, 132, 4, 6, 64⟩,
  ⟨950, 144, 4, 6, 64⟩,
  ⟨950, 146, 4, 6, 80⟩,
  ⟨950, 148, 4, 6, 82⟩,
  ⟨950, 160, 4, 6, 64⟩,
  ⟨950, 162, 4, 6, 80⟩,
  ⟨950, 164, 4, 6, 80⟩,
  ⟨950, 256, 4, 6, 42⟩,
  ⟨950, 258, 4, 6, 64⟩,
  ⟨950, 260, 4, 6, 64⟩,
  ⟨950, 272, 4, 6, 64⟩,
  ⟨950, 274, 4, 6, 80⟩,
  ⟨950, 276, 4, 6, 82⟩,
  ⟨950, 288, 4, 6, 64⟩,
  ⟨950, 290, 4, 6, 80⟩,
  ⟨950, 292, 4, 6, 80⟩,
  ⟨950, 384, 4, 6, 64⟩,
  ⟨950, 386, 4, 8, 80⟩,
  ⟨950, 388, 4, 8, 80⟩,
  ⟨950, 400, 4, 8, 80⟩,
  ⟨950, 402, 4, 8, 90⟩,
  ⟨950, 404, 4, 8, 92⟩,
  ⟨950, 416, 4, 8, 80⟩,
  ⟨950, 418, 3, 9, 88⟩,
  ⟨950, 420, 4, 8, 90⟩,
  ⟨950, 512, 4, 6, 42⟩,
  ⟨950, 514, 4, 6, 64⟩,
  ⟨950, 516, 4, 6, 64⟩,
  ⟨950, 528, 4, 6, 64⟩,
  ⟨950, 530, 4, 6, 80⟩,
  ⟨950, 532, 4, 6, 82⟩,
  ⟨950, 544, 4, 6, 64⟩,
  ⟨950, 546, 4, 6, 80⟩,
  ⟨950, 548, 4, 6, 80⟩,
  ⟨950, 640, 4, 6, 64⟩,
  ⟨950, 642, 4, 8, 80⟩,
  ⟨950, 644, 4, 8, 80⟩,
  ⟨950, 656, 4, 8, 80⟩,
  ⟨950, 658, 4, 8, 90⟩,
  ⟨950, 660, 4, 8, 92⟩,
  ⟨950, 672, 4, 8, 80⟩,
  ⟨950, 674, 3, 9, 88⟩,
  ⟨950, 676, 4, 8, 90⟩,
  ⟨950, 768, 4, 6, 64⟩,
  ⟨950, 770, 4, 8, 80⟩,
  ⟨950, 772, 4, 8, 80⟩,
  ⟨950, 784, 4, 8, 80⟩,
  ⟨950, 786, 4, 8, 90⟩,
  ⟨950, 788, 4, 8, 92⟩,
  ⟨950, 800, 4, 8, 80⟩,
  ⟨950, 802, 3, 9, 88⟩,
  ⟨950, 804, 4, 8, 90⟩,
  ⟨950, 896, 3, 9, 79⟩,
  ⟨950, 898, 3, 10, 87⟩,
  ⟨950, 900, 2, 10, 88⟩,
  ⟨950, 912, 2, 10, 88⟩,
  ⟨950, 914, 2, 10, 88⟩,
  ⟨950, 916, 2, 10, 92⟩,
  ⟨950, 928, 3, 10, 87⟩,
  ⟨950, 930, 2, 10, 88⟩,
  ⟨950, 932, 2, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange950Keys : erdos1011PriceS10A6L7EdgeRange950Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange950Domain 950 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange950Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange950Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange950 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 951) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange950Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange950Keys erdos1011PriceS10A6L7EdgeRange950Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange950
