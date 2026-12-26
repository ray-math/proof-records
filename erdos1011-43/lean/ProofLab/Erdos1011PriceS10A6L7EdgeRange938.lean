import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange938Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange938Table : List Erdos1011PriceWitness := [
  ⟨938, 2, 8, 4, 46⟩,
  ⟨938, 8, 8, 4, 44⟩,
  ⟨938, 10, 6, 4, 72⟩,
  ⟨938, 32, 8, 4, 46⟩,
  ⟨938, 34, 6, 4, 72⟩,
  ⟨938, 40, 6, 4, 72⟩,
  ⟨938, 42, 6, 6, 84⟩,
  ⟨938, 128, 6, 8, 46⟩,
  ⟨938, 130, 6, 8, 72⟩,
  ⟨938, 136, 6, 6, 72⟩,
  ⟨938, 138, 6, 8, 86⟩,
  ⟨938, 160, 6, 8, 72⟩,
  ⟨938, 162, 6, 8, 86⟩,
  ⟨938, 168, 6, 8, 86⟩,
  ⟨938, 170, 6, 8, 88⟩,
  ⟨938, 256, 6, 8, 46⟩,
  ⟨938, 258, 6, 8, 72⟩,
  ⟨938, 264, 6, 6, 72⟩,
  ⟨938, 266, 6, 8, 86⟩,
  ⟨938, 288, 6, 8, 72⟩,
  ⟨938, 290, 6, 8, 86⟩,
  ⟨938, 296, 6, 8, 86⟩,
  ⟨938, 298, 6, 8, 88⟩,
  ⟨938, 384, 6, 8, 72⟩,
  ⟨938, 386, 4, 8, 86⟩,
  ⟨938, 392, 4, 8, 86⟩,
  ⟨938, 394, 4, 8, 92⟩,
  ⟨938, 416, 4, 8, 86⟩,
  ⟨938, 418, 4, 8, 90⟩,
  ⟨938, 424, 4, 8, 92⟩,
  ⟨938, 426, 6, 10, 84⟩,
  ⟨938, 512, 6, 8, 46⟩,
  ⟨938, 514, 6, 8, 72⟩,
  ⟨938, 520, 6, 6, 72⟩,
  ⟨938, 522, 6, 8, 86⟩,
  ⟨938, 544, 6, 8, 72⟩,
  ⟨938, 546, 6, 8, 86⟩,
  ⟨938, 552, 6, 8, 86⟩,
  ⟨938, 554, 6, 8, 88⟩,
  ⟨938, 640, 6, 8, 72⟩,
  ⟨938, 642, 4, 8, 86⟩,
  ⟨938, 648, 4, 8, 86⟩,
  ⟨938, 650, 4, 8, 92⟩,
  ⟨938, 672, 4, 8, 86⟩,
  ⟨938, 674, 4, 8, 90⟩,
  ⟨938, 680, 4, 8, 92⟩,
  ⟨938, 682, 6, 10, 84⟩,
  ⟨938, 768, 6, 8, 72⟩,
  ⟨938, 770, 4, 8, 86⟩,
  ⟨938, 776, 4, 8, 86⟩,
  ⟨938, 778, 4, 8, 92⟩,
  ⟨938, 800, 4, 8, 86⟩,
  ⟨938, 802, 4, 8, 90⟩,
  ⟨938, 808, 4, 8, 92⟩,
  ⟨938, 810, 6, 10, 84⟩,
  ⟨938, 896, 3, 10, 73⟩,
  ⟨938, 898, 2, 10, 76⟩,
  ⟨938, 904, 2, 10, 76⟩,
  ⟨938, 906, 0, 12, 76⟩,
  ⟨938, 928, 2, 10, 76⟩,
  ⟨938, 930, 0, 12, 70⟩,
  ⟨938, 936, 0, 12, 76⟩,
  ⟨938, 938, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L7EdgeRange938Keys : erdos1011PriceS10A6L7EdgeRange938Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange938Domain 938 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange938Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange938Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange938 {R J : Nat}
    (hR : 938 ≤ R ∧ R < 939) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange938Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange938Keys erdos1011PriceS10A6L7EdgeRange938Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange938
