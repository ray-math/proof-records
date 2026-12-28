import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange306Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange306Table : List Erdos1011PriceWitness := [
  ⟨306, 2, 10, 8, 48⟩,
  ⟨306, 16, 10, 8, 48⟩,
  ⟨306, 18, 10, 10, 68⟩,
  ⟨306, 32, 10, 12, 46⟩,
  ⟨306, 34, 10, 12, 68⟩,
  ⟨306, 48, 10, 12, 68⟩,
  ⟨306, 50, 10, 12, 70⟩,
  ⟨306, 256, 10, 12, 46⟩,
  ⟨306, 258, 10, 12, 68⟩,
  ⟨306, 272, 10, 12, 68⟩,
  ⟨306, 274, 10, 12, 70⟩,
  ⟨306, 288, 8, 12, 60⟩,
  ⟨306, 290, 8, 12, 62⟩,
  ⟨306, 304, 8, 12, 62⟩,
  ⟨306, 306, 0, 12, 48⟩,
  ⟨307, 1, 10, 10, 50⟩,
  ⟨307, 2, 10, 8, 50⟩,
  ⟨307, 16, 10, 8, 50⟩,
  ⟨307, 18, 8, 10, 80⟩,
  ⟨307, 32, 10, 10, 50⟩,
  ⟨307, 33, 8, 10, 80⟩,
  ⟨307, 34, 8, 10, 80⟩,
  ⟨307, 48, 8, 10, 80⟩,
  ⟨307, 50, 8, 10, 92⟩,
  ⟨307, 256, 10, 10, 50⟩,
  ⟨307, 257, 8, 10, 80⟩,
  ⟨307, 258, 8, 10, 80⟩,
  ⟨307, 272, 8, 10, 80⟩,
  ⟨307, 274, 8, 10, 92⟩,
  ⟨307, 288, 8, 10, 80⟩,
  ⟨307, 289, 8, 12, 88⟩,
  ⟨307, 290, 8, 12, 90⟩,
  ⟨307, 304, 8, 12, 90⟩,
  ⟨307, 306, 8, 12, 84⟩,
  ⟨308, 4, 10, 8, 48⟩,
  ⟨308, 16, 10, 8, 48⟩,
  ⟨308, 20, 10, 10, 68⟩,
  ⟨308, 32, 10, 12, 46⟩,
  ⟨308, 36, 10, 12, 68⟩,
  ⟨308, 48, 10, 12, 68⟩,
  ⟨308, 52, 10, 12, 70⟩,
  ⟨308, 256, 10, 12, 46⟩,
  ⟨308, 260, 10, 12, 68⟩,
  ⟨308, 272, 10, 12, 68⟩,
  ⟨308, 276, 10, 12, 70⟩,
  ⟨308, 288, 8, 12, 60⟩,
  ⟨308, 292, 8, 12, 62⟩,
  ⟨308, 304, 8, 12, 62⟩,
  ⟨308, 308, 0, 12, 48⟩,
  ⟨309, 1, 10, 8, 54⟩,
  ⟨309, 4, 10, 6, 52⟩,
  ⟨309, 5, 10, 8, 84⟩,
  ⟨309, 16, 10, 8, 54⟩,
  ⟨309, 20, 10, 8, 84⟩,
  ⟨309, 32, 10, 10, 54⟩,
  ⟨309, 33, 10, 10, 86⟩,
  ⟨309, 36, 10, 10, 84⟩,
  ⟨309, 37, 10, 10, 98⟩,
  ⟨309, 48, 10, 10, 86⟩,
  ⟨309, 52, 10, 10, 98⟩,
  ⟨309, 256, 10, 10, 54⟩,
  ⟨309, 257, 10, 10, 86⟩,
  ⟨309, 260, 10, 10, 84⟩,
  ⟨309, 261, 10, 10, 98⟩,
  ⟨309, 272, 10, 10, 86⟩,
  ⟨309, 276, 10, 10, 98⟩,
  ⟨309, 288, 8, 12, 76⟩,
  ⟨309, 289, 6, 12, 86⟩,
  ⟨309, 292, 8, 12, 88⟩,
  ⟨309, 293, 8, 12, 82⟩,
  ⟨309, 304, 6, 12, 86⟩,
  ⟨309, 308, 8, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange306Keys : erdos1011PriceS10A6L5StarRange306Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange306Domain 306 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange306Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange306Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange306 {R J : Nat}
    (hR : 306 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange306Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange306Keys erdos1011PriceS10A6L5StarRange306Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange306
