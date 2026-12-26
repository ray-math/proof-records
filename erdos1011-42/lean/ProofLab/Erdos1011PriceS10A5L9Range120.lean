import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range120Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 8, 8, 36⟩,
  ⟨120, 16, 8, 8, 36⟩,
  ⟨120, 32, 8, 8, 36⟩,
  ⟨120, 40, 8, 10, 54⟩,
  ⟨120, 64, 8, 8, 36⟩,
  ⟨120, 72, 8, 8, 54⟩,
  ⟨120, 80, 8, 10, 54⟩,
  ⟨121, 1, 8, 6, 40⟩,
  ⟨121, 8, 8, 8, 40⟩,
  ⟨121, 9, 8, 8, 64⟩,
  ⟨121, 16, 8, 8, 40⟩,
  ⟨121, 17, 8, 8, 66⟩,
  ⟨121, 32, 8, 8, 40⟩,
  ⟨121, 33, 8, 8, 66⟩,
  ⟨121, 40, 8, 8, 68⟩,
  ⟨121, 41, 6, 10, 78⟩,
  ⟨121, 64, 8, 8, 40⟩,
  ⟨121, 65, 8, 8, 64⟩,
  ⟨121, 72, 8, 8, 66⟩,
  ⟨121, 73, 8, 8, 74⟩,
  ⟨121, 80, 8, 8, 68⟩,
  ⟨121, 81, 6, 10, 78⟩,
  ⟨122, 2, 8, 6, 42⟩,
  ⟨122, 8, 8, 6, 44⟩,
  ⟨122, 10, 8, 8, 68⟩,
  ⟨122, 16, 8, 8, 44⟩,
  ⟨122, 18, 8, 8, 68⟩,
  ⟨122, 32, 8, 8, 44⟩,
  ⟨122, 34, 8, 8, 68⟩,
  ⟨122, 40, 8, 8, 70⟩,
  ⟨122, 42, 8, 10, 80⟩,
  ⟨122, 64, 8, 8, 44⟩,
  ⟨122, 66, 8, 8, 68⟩,
  ⟨122, 72, 8, 8, 68⟩,
  ⟨122, 74, 8, 8, 78⟩,
  ⟨122, 80, 8, 10, 70⟩,
  ⟨122, 82, 8, 10, 80⟩,
  ⟨123, 1, 6, 6, 48⟩,
  ⟨123, 2, 8, 6, 46⟩,
  ⟨123, 8, 8, 6, 46⟩,
  ⟨123, 9, 6, 6, 74⟩,
  ⟨123, 10, 6, 6, 76⟩,
  ⟨123, 16, 6, 8, 46⟩,
  ⟨123, 17, 6, 8, 72⟩,
  ⟨123, 18, 6, 8, 72⟩,
  ⟨123, 32, 6, 8, 46⟩,
  ⟨123, 33, 6, 8, 72⟩,
  ⟨123, 34, 6, 8, 72⟩,
  ⟨123, 40, 6, 8, 72⟩,
  ⟨123, 41, 6, 8, 88⟩,
  ⟨123, 42, 6, 8, 90⟩,
  ⟨123, 64, 6, 6, 48⟩,
  ⟨123, 65, 6, 8, 72⟩,
  ⟨123, 66, 6, 6, 74⟩,
  ⟨123, 72, 6, 6, 74⟩,
  ⟨123, 73, 6, 8, 86⟩,
  ⟨123, 74, 6, 8, 90⟩,
  ⟨123, 80, 6, 8, 72⟩,
  ⟨123, 81, 6, 8, 88⟩,
  ⟨123, 82, 6, 8, 88⟩,
  ⟨124, 4, 8, 6, 40⟩,
  ⟨124, 8, 8, 8, 40⟩,
  ⟨124, 16, 8, 8, 40⟩,
  ⟨124, 20, 8, 8, 66⟩,
  ⟨124, 32, 8, 8, 40⟩,
  ⟨124, 36, 8, 8, 66⟩,
  ⟨124, 40, 6, 10, 66⟩,
  ⟨124, 64, 8, 6, 40⟩,
  ⟨124, 68, 8, 8, 64⟩,
  ⟨124, 72, 8, 8, 66⟩,
  ⟨124, 80, 8, 8, 66⟩,
  ⟨124, 84, 6, 10, 78⟩]

theorem erdos1011PriceS10A5L9Range120Keys : erdos1011PriceS10A5L9Range120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range120Domain 120 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range120Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 125) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range120Keys erdos1011PriceS10A5L9Range120Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range120
