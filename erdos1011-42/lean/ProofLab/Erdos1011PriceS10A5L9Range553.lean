import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range553Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range553Table : List Erdos1011PriceWitness := [
  ⟨553, 1, 8, 8, 36⟩,
  ⟨553, 8, 8, 6, 36⟩,
  ⟨553, 9, 8, 8, 52⟩,
  ⟨553, 32, 8, 6, 34⟩,
  ⟨553, 33, 8, 8, 52⟩,
  ⟨553, 40, 8, 8, 52⟩,
  ⟨553, 41, 8, 8, 52⟩,
  ⟨553, 512, 6, 10, 34⟩,
  ⟨553, 513, 6, 10, 46⟩,
  ⟨553, 520, 6, 10, 48⟩,
  ⟨553, 521, 6, 10, 48⟩,
  ⟨553, 544, 6, 8, 50⟩,
  ⟨553, 545, 6, 10, 50⟩,
  ⟨553, 552, 6, 10, 52⟩,
  ⟨553, 553, 0, 10, 40⟩,
  ⟨554, 2, 8, 6, 38⟩,
  ⟨554, 8, 8, 6, 36⟩,
  ⟨554, 10, 8, 6, 54⟩,
  ⟨554, 32, 8, 6, 38⟩,
  ⟨554, 34, 8, 6, 54⟩,
  ⟨554, 40, 8, 6, 54⟩,
  ⟨554, 42, 8, 8, 54⟩,
  ⟨554, 512, 6, 10, 32⟩,
  ⟨554, 514, 6, 10, 46⟩,
  ⟨554, 520, 6, 10, 48⟩,
  ⟨554, 522, 6, 10, 50⟩,
  ⟨554, 544, 6, 10, 46⟩,
  ⟨554, 546, 4, 10, 48⟩,
  ⟨554, 552, 6, 10, 50⟩,
  ⟨554, 554, 0, 10, 40⟩,
  ⟨555, 1, 8, 8, 42⟩,
  ⟨555, 2, 8, 6, 42⟩,
  ⟨555, 8, 8, 4, 40⟩,
  ⟨555, 9, 8, 6, 66⟩,
  ⟨555, 10, 8, 6, 66⟩,
  ⟨555, 32, 8, 6, 40⟩,
  ⟨555, 33, 8, 8, 66⟩,
  ⟨555, 34, 8, 6, 64⟩,
  ⟨555, 40, 8, 6, 62⟩,
  ⟨555, 41, 8, 8, 74⟩,
  ⟨555, 42, 8, 8, 74⟩,
  ⟨555, 512, 6, 8, 40⟩,
  ⟨555, 513, 6, 10, 58⟩,
  ⟨555, 514, 6, 8, 60⟩,
  ⟨555, 520, 6, 8, 60⟩,
  ⟨555, 521, 6, 8, 68⟩,
  ⟨555, 522, 6, 8, 70⟩,
  ⟨555, 544, 6, 8, 60⟩,
  ⟨555, 545, 4, 10, 68⟩,
  ⟨555, 546, 6, 8, 68⟩,
  ⟨555, 552, 6, 8, 68⟩,
  ⟨555, 553, 6, 10, 66⟩,
  ⟨555, 554, 6, 10, 68⟩,
  ⟨556, 4, 8, 8, 34⟩,
  ⟨556, 8, 8, 6, 34⟩,
  ⟨556, 32, 8, 6, 32⟩,
  ⟨556, 36, 8, 8, 50⟩,
  ⟨556, 40, 8, 8, 50⟩,
  ⟨556, 512, 8, 8, 34⟩,
  ⟨556, 516, 6, 10, 46⟩,
  ⟨556, 520, 6, 8, 50⟩,
  ⟨556, 544, 6, 8, 50⟩,
  ⟨556, 548, 6, 10, 50⟩,
  ⟨556, 552, 6, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range553Keys : erdos1011PriceS10A5L9Range553Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range553Domain 553 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range553Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range553Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range553 {R J : Nat}
    (hR : 553 ≤ R ∧ R < 557) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range553Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range553Keys erdos1011PriceS10A5L9Range553Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range553
