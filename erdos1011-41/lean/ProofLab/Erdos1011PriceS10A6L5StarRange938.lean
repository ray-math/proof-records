import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange938Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange938Table : List Erdos1011PriceWitness := [
  ⟨938, 2, 8, 4, 46⟩,
  ⟨938, 8, 8, 4, 46⟩,
  ⟨938, 10, 6, 6, 76⟩,
  ⟨938, 32, 8, 8, 48⟩,
  ⟨938, 34, 6, 8, 76⟩,
  ⟨938, 40, 6, 8, 76⟩,
  ⟨938, 42, 6, 8, 90⟩,
  ⟨938, 128, 8, 8, 48⟩,
  ⟨938, 130, 6, 8, 76⟩,
  ⟨938, 136, 6, 8, 76⟩,
  ⟨938, 138, 6, 8, 90⟩,
  ⟨938, 160, 6, 8, 76⟩,
  ⟨938, 162, 6, 8, 92⟩,
  ⟨938, 168, 6, 8, 92⟩,
  ⟨938, 170, 6, 10, 96⟩,
  ⟨938, 256, 8, 8, 48⟩,
  ⟨938, 258, 6, 8, 76⟩,
  ⟨938, 264, 6, 8, 76⟩,
  ⟨938, 266, 6, 8, 90⟩,
  ⟨938, 288, 6, 8, 76⟩,
  ⟨938, 290, 6, 8, 92⟩,
  ⟨938, 296, 6, 8, 92⟩,
  ⟨938, 298, 6, 10, 96⟩,
  ⟨938, 384, 6, 8, 76⟩,
  ⟨938, 386, 6, 8, 92⟩,
  ⟨938, 392, 6, 8, 92⟩,
  ⟨938, 394, 6, 10, 96⟩,
  ⟨938, 416, 4, 10, 92⟩,
  ⟨938, 418, 4, 10, 98⟩,
  ⟨938, 424, 4, 10, 98⟩,
  ⟨938, 426, 6, 10, 94⟩,
  ⟨938, 512, 8, 8, 48⟩,
  ⟨938, 514, 6, 8, 76⟩,
  ⟨938, 520, 6, 8, 76⟩,
  ⟨938, 522, 6, 8, 90⟩,
  ⟨938, 544, 6, 8, 76⟩,
  ⟨938, 546, 6, 8, 92⟩,
  ⟨938, 552, 6, 8, 92⟩,
  ⟨938, 554, 6, 10, 96⟩,
  ⟨938, 640, 6, 8, 76⟩,
  ⟨938, 642, 6, 8, 92⟩,
  ⟨938, 648, 6, 8, 92⟩,
  ⟨938, 650, 6, 10, 96⟩,
  ⟨938, 672, 4, 10, 92⟩,
  ⟨938, 674, 4, 10, 98⟩,
  ⟨938, 680, 4, 10, 98⟩,
  ⟨938, 682, 6, 10, 94⟩,
  ⟨938, 768, 6, 8, 76⟩,
  ⟨938, 770, 6, 8, 92⟩,
  ⟨938, 776, 6, 8, 92⟩,
  ⟨938, 778, 6, 10, 96⟩,
  ⟨938, 800, 4, 10, 92⟩,
  ⟨938, 802, 4, 10, 98⟩,
  ⟨938, 808, 4, 10, 98⟩,
  ⟨938, 810, 6, 10, 94⟩,
  ⟨938, 896, 4, 10, 92⟩,
  ⟨938, 898, 4, 10, 98⟩,
  ⟨938, 904, 4, 10, 98⟩,
  ⟨938, 906, 6, 10, 94⟩,
  ⟨938, 928, 2, 12, 82⟩,
  ⟨938, 930, 0, 12, 76⟩,
  ⟨938, 936, 0, 12, 76⟩,
  ⟨938, 938, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange938Keys : erdos1011PriceS10A6L5StarRange938Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange938Domain 938 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange938Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange938Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange938 {R J : Nat}
    (hR : 938 ≤ R ∧ R < 939) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange938Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange938Keys erdos1011PriceS10A6L5StarRange938Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange938
