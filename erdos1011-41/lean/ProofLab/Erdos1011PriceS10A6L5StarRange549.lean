import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange549Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange549Table : List Erdos1011PriceWitness := [
  ⟨549, 1, 10, 8, 48⟩,
  ⟨549, 4, 10, 8, 48⟩,
  ⟨549, 5, 10, 10, 68⟩,
  ⟨549, 32, 10, 12, 46⟩,
  ⟨549, 33, 10, 12, 68⟩,
  ⟨549, 36, 10, 12, 68⟩,
  ⟨549, 37, 10, 12, 70⟩,
  ⟨549, 512, 10, 12, 46⟩,
  ⟨549, 513, 10, 12, 68⟩,
  ⟨549, 516, 10, 12, 68⟩,
  ⟨549, 517, 10, 12, 70⟩,
  ⟨549, 544, 8, 12, 60⟩,
  ⟨549, 545, 8, 12, 62⟩,
  ⟨549, 548, 8, 12, 62⟩,
  ⟨549, 549, 0, 12, 48⟩,
  ⟨550, 2, 10, 10, 44⟩,
  ⟨550, 4, 10, 10, 44⟩,
  ⟨550, 32, 10, 10, 44⟩,
  ⟨550, 34, 10, 12, 66⟩,
  ⟨550, 36, 10, 12, 66⟩,
  ⟨550, 512, 10, 10, 44⟩,
  ⟨550, 514, 10, 12, 66⟩,
  ⟨550, 516, 10, 12, 66⟩,
  ⟨550, 544, 8, 12, 64⟩,
  ⟨550, 546, 8, 12, 64⟩,
  ⟨550, 548, 8, 12, 64⟩,
  ⟨551, 1, 10, 8, 50⟩,
  ⟨551, 2, 10, 10, 50⟩,
  ⟨551, 4, 10, 8, 50⟩,
  ⟨551, 5, 8, 10, 80⟩,
  ⟨551, 32, 10, 10, 50⟩,
  ⟨551, 33, 8, 10, 80⟩,
  ⟨551, 34, 8, 10, 80⟩,
  ⟨551, 36, 8, 10, 80⟩,
  ⟨551, 37, 8, 10, 92⟩,
  ⟨551, 512, 10, 10, 50⟩,
  ⟨551, 513, 8, 10, 80⟩,
  ⟨551, 514, 8, 10, 80⟩,
  ⟨551, 516, 8, 10, 80⟩,
  ⟨551, 517, 8, 10, 92⟩,
  ⟨551, 544, 8, 10, 80⟩,
  ⟨551, 545, 8, 12, 90⟩,
  ⟨551, 546, 8, 12, 88⟩,
  ⟨551, 548, 8, 12, 90⟩,
  ⟨551, 549, 8, 12, 84⟩,
  ⟨552, 8, 10, 10, 42⟩,
  ⟨552, 32, 10, 12, 38⟩,
  ⟨552, 40, 10, 12, 50⟩,
  ⟨552, 512, 10, 12, 38⟩,
  ⟨552, 520, 10, 12, 50⟩,
  ⟨552, 544, 8, 12, 44⟩,
  ⟨552, 552, 0, 12, 36⟩,
  ⟨553, 1, 10, 8, 48⟩,
  ⟨553, 8, 10, 8, 48⟩,
  ⟨553, 9, 10, 10, 68⟩,
  ⟨553, 32, 10, 12, 46⟩,
  ⟨553, 33, 10, 12, 68⟩,
  ⟨553, 40, 10, 12, 68⟩,
  ⟨553, 41, 10, 12, 70⟩,
  ⟨553, 512, 10, 12, 46⟩,
  ⟨553, 513, 10, 12, 68⟩,
  ⟨553, 520, 10, 12, 68⟩,
  ⟨553, 521, 10, 12, 70⟩,
  ⟨553, 544, 8, 12, 60⟩,
  ⟨553, 545, 8, 12, 62⟩,
  ⟨553, 552, 8, 12, 62⟩,
  ⟨553, 553, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange549Keys : erdos1011PriceS10A6L5StarRange549Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange549Domain 549 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange549Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange549Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange549 {R J : Nat}
    (hR : 549 ≤ R ∧ R < 554) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange549Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange549Keys erdos1011PriceS10A6L5StarRange549Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange549
