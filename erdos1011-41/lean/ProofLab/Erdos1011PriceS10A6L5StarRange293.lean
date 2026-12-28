import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange293Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange293Table : List Erdos1011PriceWitness := [
  ⟨293, 1, 10, 8, 48⟩,
  ⟨293, 4, 10, 8, 48⟩,
  ⟨293, 5, 10, 10, 68⟩,
  ⟨293, 32, 10, 12, 46⟩,
  ⟨293, 33, 10, 12, 68⟩,
  ⟨293, 36, 10, 12, 68⟩,
  ⟨293, 37, 10, 12, 70⟩,
  ⟨293, 256, 10, 12, 46⟩,
  ⟨293, 257, 10, 12, 68⟩,
  ⟨293, 260, 10, 12, 68⟩,
  ⟨293, 261, 10, 12, 70⟩,
  ⟨293, 288, 8, 12, 60⟩,
  ⟨293, 289, 8, 12, 62⟩,
  ⟨293, 292, 8, 12, 62⟩,
  ⟨293, 293, 0, 12, 48⟩,
  ⟨294, 2, 10, 10, 44⟩,
  ⟨294, 4, 10, 10, 44⟩,
  ⟨294, 32, 10, 10, 44⟩,
  ⟨294, 34, 10, 12, 66⟩,
  ⟨294, 36, 10, 12, 66⟩,
  ⟨294, 256, 10, 10, 44⟩,
  ⟨294, 258, 10, 12, 66⟩,
  ⟨294, 260, 10, 12, 66⟩,
  ⟨294, 288, 8, 12, 64⟩,
  ⟨294, 290, 8, 12, 64⟩,
  ⟨294, 292, 8, 12, 64⟩,
  ⟨295, 1, 10, 8, 50⟩,
  ⟨295, 2, 10, 10, 50⟩,
  ⟨295, 4, 10, 8, 50⟩,
  ⟨295, 5, 8, 10, 80⟩,
  ⟨295, 32, 10, 10, 50⟩,
  ⟨295, 33, 8, 10, 80⟩,
  ⟨295, 34, 8, 10, 80⟩,
  ⟨295, 36, 8, 10, 80⟩,
  ⟨295, 37, 8, 10, 92⟩,
  ⟨295, 256, 10, 10, 50⟩,
  ⟨295, 257, 8, 10, 80⟩,
  ⟨295, 258, 8, 10, 80⟩,
  ⟨295, 260, 8, 10, 80⟩,
  ⟨295, 261, 8, 10, 92⟩,
  ⟨295, 288, 8, 10, 80⟩,
  ⟨295, 289, 8, 12, 90⟩,
  ⟨295, 290, 8, 12, 88⟩,
  ⟨295, 292, 8, 12, 90⟩,
  ⟨295, 293, 8, 12, 84⟩,
  ⟨296, 8, 10, 10, 42⟩,
  ⟨296, 32, 10, 12, 38⟩,
  ⟨296, 40, 10, 12, 50⟩,
  ⟨296, 256, 10, 12, 38⟩,
  ⟨296, 264, 10, 12, 50⟩,
  ⟨296, 288, 8, 12, 44⟩,
  ⟨296, 296, 0, 12, 36⟩,
  ⟨297, 1, 10, 8, 48⟩,
  ⟨297, 8, 10, 8, 48⟩,
  ⟨297, 9, 10, 10, 68⟩,
  ⟨297, 32, 10, 12, 46⟩,
  ⟨297, 33, 10, 12, 68⟩,
  ⟨297, 40, 10, 12, 68⟩,
  ⟨297, 41, 10, 12, 70⟩,
  ⟨297, 256, 10, 12, 46⟩,
  ⟨297, 257, 10, 12, 68⟩,
  ⟨297, 264, 10, 12, 68⟩,
  ⟨297, 265, 10, 12, 70⟩,
  ⟨297, 288, 8, 12, 60⟩,
  ⟨297, 289, 8, 12, 62⟩,
  ⟨297, 296, 8, 12, 62⟩,
  ⟨297, 297, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange293Keys : erdos1011PriceS10A6L5StarRange293Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange293Domain 293 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange293Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange293Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange293 {R J : Nat}
    (hR : 293 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange293Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange293Keys erdos1011PriceS10A6L5StarRange293Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange293
