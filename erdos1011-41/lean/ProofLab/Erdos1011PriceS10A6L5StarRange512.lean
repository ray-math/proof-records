import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange512Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange512Table : List Erdos1011PriceWitness := [
  ⟨512, 512, 0, 12, 12⟩,
  ⟨513, 1, 10, 12, 54⟩,
  ⟨513, 512, 10, 12, 26⟩,
  ⟨513, 513, 0, 12, 24⟩,
  ⟨514, 2, 10, 12, 54⟩,
  ⟨514, 512, 10, 12, 26⟩,
  ⟨514, 514, 0, 12, 24⟩,
  ⟨515, 1, 10, 12, 50⟩,
  ⟨515, 2, 10, 12, 50⟩,
  ⟨515, 512, 10, 12, 40⟩,
  ⟨515, 513, 10, 12, 48⟩,
  ⟨515, 514, 10, 12, 48⟩,
  ⟨516, 4, 10, 12, 54⟩,
  ⟨516, 512, 10, 12, 26⟩,
  ⟨516, 516, 0, 12, 24⟩,
  ⟨517, 1, 10, 10, 56⟩,
  ⟨517, 4, 10, 10, 56⟩,
  ⟨517, 5, 10, 12, 66⟩,
  ⟨517, 512, 10, 12, 36⟩,
  ⟨517, 513, 10, 12, 46⟩,
  ⟨517, 516, 10, 12, 46⟩,
  ⟨517, 517, 0, 12, 36⟩,
  ⟨518, 2, 10, 12, 50⟩,
  ⟨518, 4, 10, 12, 50⟩,
  ⟨518, 512, 10, 12, 40⟩,
  ⟨518, 514, 10, 12, 48⟩,
  ⟨518, 516, 10, 12, 48⟩,
  ⟨519, 1, 10, 10, 52⟩,
  ⟨519, 2, 10, 12, 50⟩,
  ⟨519, 4, 10, 10, 52⟩,
  ⟨519, 5, 10, 12, 72⟩,
  ⟨519, 512, 10, 12, 50⟩,
  ⟨519, 513, 10, 12, 70⟩,
  ⟨519, 514, 10, 12, 68⟩,
  ⟨519, 516, 10, 12, 70⟩,
  ⟨519, 517, 10, 12, 70⟩,
  ⟨520, 8, 10, 12, 54⟩,
  ⟨520, 512, 10, 12, 26⟩,
  ⟨520, 520, 0, 12, 24⟩,
  ⟨521, 1, 10, 10, 56⟩,
  ⟨521, 8, 10, 10, 56⟩,
  ⟨521, 9, 10, 12, 66⟩,
  ⟨521, 512, 10, 12, 36⟩,
  ⟨521, 513, 10, 12, 46⟩,
  ⟨521, 520, 10, 12, 46⟩,
  ⟨521, 521, 0, 12, 36⟩,
  ⟨522, 2, 10, 10, 56⟩,
  ⟨522, 8, 10, 10, 56⟩,
  ⟨522, 10, 10, 12, 66⟩,
  ⟨522, 512, 10, 12, 36⟩,
  ⟨522, 514, 10, 12, 46⟩,
  ⟨522, 520, 10, 12, 46⟩,
  ⟨522, 522, 0, 12, 36⟩,
  ⟨523, 1, 10, 10, 56⟩,
  ⟨523, 2, 10, 10, 56⟩,
  ⟨523, 8, 10, 8, 56⟩,
  ⟨523, 9, 10, 10, 78⟩,
  ⟨523, 10, 10, 10, 78⟩,
  ⟨523, 512, 10, 12, 46⟩,
  ⟨523, 513, 10, 12, 66⟩,
  ⟨523, 514, 10, 12, 66⟩,
  ⟨523, 520, 10, 12, 68⟩,
  ⟨523, 521, 10, 12, 68⟩,
  ⟨523, 522, 10, 12, 68⟩,
  ⟨524, 4, 10, 12, 50⟩,
  ⟨524, 8, 10, 12, 50⟩,
  ⟨524, 512, 10, 12, 40⟩,
  ⟨524, 516, 10, 12, 48⟩,
  ⟨524, 520, 10, 12, 48⟩,
  ⟨525, 1, 10, 8, 56⟩,
  ⟨525, 4, 10, 10, 56⟩,
  ⟨525, 5, 10, 10, 78⟩,
  ⟨525, 8, 10, 10, 56⟩,
  ⟨525, 9, 10, 10, 78⟩,
  ⟨525, 512, 10, 12, 46⟩,
  ⟨525, 513, 10, 12, 68⟩,
  ⟨525, 516, 10, 12, 66⟩,
  ⟨525, 517, 10, 12, 68⟩,
  ⟨525, 520, 10, 12, 66⟩,
  ⟨525, 521, 10, 12, 68⟩]

theorem erdos1011PriceS10A6L5StarRange512Keys : erdos1011PriceS10A6L5StarRange512Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange512Domain 512 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange512Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange512Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange512 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange512Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange512Keys erdos1011PriceS10A6L5StarRange512Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange512
