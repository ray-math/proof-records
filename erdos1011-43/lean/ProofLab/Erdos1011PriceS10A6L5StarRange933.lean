import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange933Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange933Table : List Erdos1011PriceWitness := [
  ⟨933, 1, 8, 4, 46⟩,
  ⟨933, 4, 8, 4, 46⟩,
  ⟨933, 5, 6, 6, 76⟩,
  ⟨933, 32, 8, 8, 48⟩,
  ⟨933, 33, 6, 8, 76⟩,
  ⟨933, 36, 6, 8, 76⟩,
  ⟨933, 37, 6, 8, 90⟩,
  ⟨933, 128, 8, 8, 48⟩,
  ⟨933, 129, 6, 8, 76⟩,
  ⟨933, 132, 6, 8, 76⟩,
  ⟨933, 133, 6, 8, 90⟩,
  ⟨933, 160, 6, 8, 76⟩,
  ⟨933, 161, 6, 8, 92⟩,
  ⟨933, 164, 6, 8, 92⟩,
  ⟨933, 165, 6, 10, 96⟩,
  ⟨933, 256, 8, 8, 48⟩,
  ⟨933, 257, 6, 8, 76⟩,
  ⟨933, 260, 6, 8, 76⟩,
  ⟨933, 261, 6, 8, 90⟩,
  ⟨933, 288, 6, 8, 76⟩,
  ⟨933, 289, 6, 8, 92⟩,
  ⟨933, 292, 6, 8, 92⟩,
  ⟨933, 293, 6, 10, 96⟩,
  ⟨933, 384, 6, 8, 76⟩,
  ⟨933, 385, 6, 8, 92⟩,
  ⟨933, 388, 6, 8, 92⟩,
  ⟨933, 389, 6, 10, 96⟩,
  ⟨933, 416, 4, 10, 92⟩,
  ⟨933, 417, 4, 10, 98⟩,
  ⟨933, 420, 4, 10, 98⟩,
  ⟨933, 421, 6, 10, 94⟩,
  ⟨933, 512, 8, 8, 48⟩,
  ⟨933, 513, 6, 8, 76⟩,
  ⟨933, 516, 6, 8, 76⟩,
  ⟨933, 517, 6, 8, 90⟩,
  ⟨933, 544, 6, 8, 76⟩,
  ⟨933, 545, 6, 8, 92⟩,
  ⟨933, 548, 6, 8, 92⟩,
  ⟨933, 549, 6, 10, 96⟩,
  ⟨933, 640, 6, 8, 76⟩,
  ⟨933, 641, 6, 8, 92⟩,
  ⟨933, 644, 6, 8, 92⟩,
  ⟨933, 645, 6, 10, 96⟩,
  ⟨933, 672, 4, 10, 92⟩,
  ⟨933, 673, 4, 10, 98⟩,
  ⟨933, 676, 4, 10, 98⟩,
  ⟨933, 677, 6, 10, 94⟩,
  ⟨933, 768, 6, 8, 76⟩,
  ⟨933, 769, 6, 8, 92⟩,
  ⟨933, 772, 6, 8, 92⟩,
  ⟨933, 773, 6, 10, 96⟩,
  ⟨933, 800, 4, 10, 92⟩,
  ⟨933, 801, 4, 10, 98⟩,
  ⟨933, 804, 4, 10, 98⟩,
  ⟨933, 805, 6, 10, 94⟩,
  ⟨933, 896, 4, 10, 92⟩,
  ⟨933, 897, 4, 10, 98⟩,
  ⟨933, 900, 4, 10, 98⟩,
  ⟨933, 901, 6, 10, 94⟩,
  ⟨933, 928, 2, 12, 82⟩,
  ⟨933, 929, 0, 12, 76⟩,
  ⟨933, 932, 0, 12, 76⟩,
  ⟨933, 933, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange933Keys : erdos1011PriceS10A6L5StarRange933Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange933Domain 933 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange933Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange933Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange933 {R J : Nat}
    (hR : 933 ≤ R ∧ R < 934) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange933Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange933Keys erdos1011PriceS10A6L5StarRange933Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange933
