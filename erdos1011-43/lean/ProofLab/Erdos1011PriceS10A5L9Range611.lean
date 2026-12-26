import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range611Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range611Table : List Erdos1011PriceWitness := [
  ⟨611, 1, 6, 6, 38⟩,
  ⟨611, 2, 6, 6, 38⟩,
  ⟨611, 32, 6, 6, 38⟩,
  ⟨611, 33, 6, 8, 58⟩,
  ⟨611, 34, 6, 6, 60⟩,
  ⟨611, 64, 6, 6, 38⟩,
  ⟨611, 65, 6, 8, 56⟩,
  ⟨611, 66, 6, 8, 58⟩,
  ⟨611, 512, 6, 8, 36⟩,
  ⟨611, 513, 6, 8, 56⟩,
  ⟨611, 514, 6, 8, 56⟩,
  ⟨611, 544, 6, 8, 56⟩,
  ⟨611, 545, 6, 8, 68⟩,
  ⟨611, 546, 6, 8, 68⟩,
  ⟨611, 576, 6, 8, 56⟩,
  ⟨611, 577, 6, 8, 66⟩,
  ⟨611, 578, 6, 8, 68⟩,
  ⟨612, 4, 8, 6, 32⟩,
  ⟨612, 32, 8, 8, 32⟩,
  ⟨612, 36, 8, 8, 48⟩,
  ⟨612, 64, 8, 8, 32⟩,
  ⟨612, 68, 8, 8, 48⟩,
  ⟨612, 512, 8, 8, 32⟩,
  ⟨612, 516, 8, 8, 50⟩,
  ⟨612, 544, 6, 10, 50⟩,
  ⟨612, 548, 6, 10, 52⟩,
  ⟨612, 576, 6, 8, 52⟩,
  ⟨612, 580, 6, 10, 54⟩,
  ⟨613, 1, 8, 6, 38⟩,
  ⟨613, 4, 8, 6, 38⟩,
  ⟨613, 5, 8, 6, 62⟩,
  ⟨613, 32, 8, 8, 40⟩,
  ⟨613, 33, 6, 8, 64⟩,
  ⟨613, 36, 6, 6, 64⟩,
  ⟨613, 37, 6, 8, 72⟩,
  ⟨613, 64, 8, 8, 40⟩,
  ⟨613, 65, 6, 6, 64⟩,
  ⟨613, 68, 6, 8, 64⟩,
  ⟨613, 69, 6, 8, 72⟩,
  ⟨613, 512, 6, 8, 40⟩,
  ⟨613, 513, 6, 8, 60⟩,
  ⟨613, 516, 6, 8, 60⟩,
  ⟨613, 517, 6, 8, 70⟩,
  ⟨613, 544, 6, 8, 60⟩,
  ⟨613, 545, 6, 8, 70⟩,
  ⟨613, 548, 6, 8, 68⟩,
  ⟨613, 549, 6, 10, 68⟩,
  ⟨613, 576, 6, 8, 60⟩,
  ⟨613, 577, 6, 8, 68⟩,
  ⟨613, 580, 6, 8, 70⟩,
  ⟨613, 581, 6, 10, 68⟩,
  ⟨614, 2, 6, 6, 38⟩,
  ⟨614, 4, 6, 6, 38⟩,
  ⟨614, 32, 6, 6, 38⟩,
  ⟨614, 34, 6, 8, 58⟩,
  ⟨614, 36, 6, 8, 56⟩,
  ⟨614, 64, 6, 6, 38⟩,
  ⟨614, 66, 6, 6, 60⟩,
  ⟨614, 68, 6, 8, 58⟩,
  ⟨614, 512, 6, 8, 36⟩,
  ⟨614, 514, 6, 8, 56⟩,
  ⟨614, 516, 6, 8, 56⟩,
  ⟨614, 544, 6, 8, 56⟩,
  ⟨614, 546, 6, 8, 68⟩,
  ⟨614, 548, 6, 8, 66⟩,
  ⟨614, 576, 6, 8, 56⟩,
  ⟨614, 578, 6, 8, 68⟩,
  ⟨614, 580, 6, 8, 68⟩]

theorem erdos1011PriceS10A5L9Range611Keys : erdos1011PriceS10A5L9Range611Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range611Domain 611 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range611Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range611Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range611 {R J : Nat}
    (hR : 611 ≤ R ∧ R < 615) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range611Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range611Keys erdos1011PriceS10A5L9Range611Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range611
