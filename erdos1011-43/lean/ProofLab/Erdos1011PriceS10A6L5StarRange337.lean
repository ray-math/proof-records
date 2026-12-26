import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange337Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange337Table : List Erdos1011PriceWitness := [
  ⟨337, 1, 10, 10, 44⟩,
  ⟨337, 16, 10, 10, 44⟩,
  ⟨337, 64, 10, 10, 44⟩,
  ⟨337, 65, 10, 12, 66⟩,
  ⟨337, 80, 10, 12, 66⟩,
  ⟨337, 256, 10, 10, 44⟩,
  ⟨337, 257, 10, 12, 66⟩,
  ⟨337, 272, 10, 12, 66⟩,
  ⟨337, 320, 8, 12, 64⟩,
  ⟨337, 321, 8, 12, 64⟩,
  ⟨337, 336, 8, 12, 64⟩,
  ⟨338, 2, 10, 8, 48⟩,
  ⟨338, 16, 10, 8, 48⟩,
  ⟨338, 18, 10, 10, 68⟩,
  ⟨338, 64, 10, 12, 46⟩,
  ⟨338, 66, 10, 12, 68⟩,
  ⟨338, 80, 10, 12, 68⟩,
  ⟨338, 82, 10, 12, 70⟩,
  ⟨338, 256, 10, 12, 46⟩,
  ⟨338, 258, 10, 12, 68⟩,
  ⟨338, 272, 10, 12, 68⟩,
  ⟨338, 274, 10, 12, 70⟩,
  ⟨338, 320, 8, 12, 60⟩,
  ⟨338, 322, 8, 12, 62⟩,
  ⟨338, 336, 8, 12, 62⟩,
  ⟨338, 338, 0, 12, 48⟩,
  ⟨339, 1, 10, 10, 50⟩,
  ⟨339, 2, 10, 8, 50⟩,
  ⟨339, 16, 10, 8, 50⟩,
  ⟨339, 18, 8, 10, 80⟩,
  ⟨339, 64, 10, 10, 50⟩,
  ⟨339, 65, 8, 10, 80⟩,
  ⟨339, 66, 8, 10, 80⟩,
  ⟨339, 80, 8, 10, 80⟩,
  ⟨339, 82, 8, 10, 92⟩,
  ⟨339, 256, 10, 10, 50⟩,
  ⟨339, 257, 8, 10, 80⟩,
  ⟨339, 258, 8, 10, 80⟩,
  ⟨339, 272, 8, 10, 80⟩,
  ⟨339, 274, 8, 10, 92⟩,
  ⟨339, 320, 8, 10, 80⟩,
  ⟨339, 321, 8, 12, 88⟩,
  ⟨339, 322, 8, 12, 90⟩,
  ⟨339, 336, 8, 12, 90⟩,
  ⟨339, 338, 8, 12, 84⟩,
  ⟨340, 4, 10, 8, 48⟩,
  ⟨340, 16, 10, 8, 48⟩,
  ⟨340, 20, 10, 10, 68⟩,
  ⟨340, 64, 10, 12, 46⟩,
  ⟨340, 68, 10, 12, 68⟩,
  ⟨340, 80, 10, 12, 68⟩,
  ⟨340, 84, 10, 12, 70⟩,
  ⟨340, 256, 10, 12, 46⟩,
  ⟨340, 260, 10, 12, 68⟩,
  ⟨340, 272, 10, 12, 68⟩,
  ⟨340, 276, 10, 12, 70⟩,
  ⟨340, 320, 8, 12, 60⟩,
  ⟨340, 324, 8, 12, 62⟩,
  ⟨340, 336, 8, 12, 62⟩,
  ⟨340, 340, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange337Keys : erdos1011PriceS10A6L5StarRange337Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange337Domain 337 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange337Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange337Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange337 {R J : Nat}
    (hR : 337 ≤ R ∧ R < 341) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange337Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange337Keys erdos1011PriceS10A6L5StarRange337Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange337
