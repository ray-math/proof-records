import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange936Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange936Table : List Erdos1011PriceWitness := [
  ⟨936, 8, 8, 6, 38⟩,
  ⟨936, 32, 8, 8, 40⟩,
  ⟨936, 40, 8, 8, 64⟩,
  ⟨936, 128, 8, 8, 40⟩,
  ⟨936, 136, 8, 8, 64⟩,
  ⟨936, 160, 6, 10, 68⟩,
  ⟨936, 168, 6, 10, 78⟩,
  ⟨936, 256, 8, 8, 40⟩,
  ⟨936, 264, 8, 8, 64⟩,
  ⟨936, 288, 6, 10, 68⟩,
  ⟨936, 296, 6, 10, 78⟩,
  ⟨936, 384, 6, 10, 68⟩,
  ⟨936, 392, 6, 10, 78⟩,
  ⟨936, 416, 6, 10, 78⟩,
  ⟨936, 424, 6, 12, 78⟩,
  ⟨936, 512, 8, 8, 40⟩,
  ⟨936, 520, 8, 8, 64⟩,
  ⟨936, 544, 6, 10, 68⟩,
  ⟨936, 552, 6, 10, 78⟩,
  ⟨936, 640, 6, 10, 68⟩,
  ⟨936, 648, 6, 10, 78⟩,
  ⟨936, 672, 6, 10, 78⟩,
  ⟨936, 680, 6, 12, 78⟩,
  ⟨936, 768, 6, 10, 68⟩,
  ⟨936, 776, 6, 10, 78⟩,
  ⟨936, 800, 6, 10, 78⟩,
  ⟨936, 808, 6, 12, 78⟩,
  ⟨936, 896, 6, 10, 78⟩,
  ⟨936, 904, 6, 12, 78⟩,
  ⟨936, 928, 4, 12, 68⟩,
  ⟨936, 936, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange936Keys : erdos1011PriceS10A6L5StarRange936Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange936Domain 936 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange936Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange936Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange936 {R J : Nat}
    (hR : 936 ≤ R ∧ R < 937) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange936Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange936Keys erdos1011PriceS10A6L5StarRange936Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange936
