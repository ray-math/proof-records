import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range611Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range611Table : List Erdos1011PriceWitness := [
  ⟨611, 1, 8, 8, 40⟩,
  ⟨611, 2, 8, 8, 40⟩,
  ⟨611, 32, 8, 8, 40⟩,
  ⟨611, 33, 8, 8, 64⟩,
  ⟨611, 34, 8, 8, 64⟩,
  ⟨611, 64, 8, 8, 40⟩,
  ⟨611, 66, 8, 8, 64⟩,
  ⟨611, 512, 8, 8, 40⟩,
  ⟨611, 513, 8, 8, 64⟩,
  ⟨611, 514, 8, 8, 64⟩,
  ⟨611, 544, 8, 8, 64⟩,
  ⟨611, 545, 8, 8, 72⟩,
  ⟨611, 546, 8, 8, 72⟩,
  ⟨611, 576, 8, 8, 64⟩,
  ⟨611, 578, 8, 8, 72⟩,
  ⟨612, 4, 8, 8, 32⟩,
  ⟨612, 32, 8, 8, 32⟩,
  ⟨612, 36, 8, 8, 48⟩,
  ⟨612, 64, 8, 8, 32⟩,
  ⟨612, 68, 8, 8, 48⟩,
  ⟨612, 512, 8, 8, 32⟩,
  ⟨612, 516, 8, 8, 48⟩,
  ⟨612, 544, 8, 8, 48⟩,
  ⟨612, 548, 8, 8, 48⟩,
  ⟨612, 576, 8, 8, 48⟩,
  ⟨612, 580, 8, 8, 48⟩,
  ⟨613, 1, 8, 8, 40⟩,
  ⟨613, 4, 8, 6, 40⟩,
  ⟨613, 5, 8, 8, 64⟩,
  ⟨613, 32, 8, 8, 40⟩,
  ⟨613, 33, 8, 8, 64⟩,
  ⟨613, 36, 8, 8, 64⟩,
  ⟨613, 37, 8, 8, 72⟩,
  ⟨613, 64, 8, 8, 40⟩,
  ⟨613, 68, 8, 8, 64⟩,
  ⟨613, 512, 8, 8, 40⟩,
  ⟨613, 513, 8, 8, 64⟩,
  ⟨613, 516, 8, 8, 64⟩,
  ⟨613, 517, 8, 8, 72⟩,
  ⟨613, 544, 8, 8, 64⟩,
  ⟨613, 545, 8, 8, 72⟩,
  ⟨613, 548, 8, 8, 72⟩,
  ⟨613, 549, 8, 8, 64⟩,
  ⟨613, 576, 8, 8, 64⟩,
  ⟨613, 580, 6, 8, 72⟩,
  ⟨614, 2, 8, 8, 40⟩,
  ⟨614, 4, 8, 8, 40⟩,
  ⟨614, 32, 8, 8, 40⟩,
  ⟨614, 34, 8, 8, 64⟩,
  ⟨614, 36, 8, 8, 64⟩,
  ⟨614, 64, 8, 8, 40⟩,
  ⟨614, 66, 8, 8, 64⟩,
  ⟨614, 68, 8, 8, 64⟩,
  ⟨614, 512, 8, 8, 40⟩,
  ⟨614, 514, 8, 8, 64⟩,
  ⟨614, 516, 8, 8, 64⟩,
  ⟨614, 544, 8, 8, 64⟩,
  ⟨614, 546, 6, 8, 72⟩,
  ⟨614, 548, 6, 8, 68⟩,
  ⟨614, 576, 8, 8, 64⟩,
  ⟨614, 578, 8, 8, 72⟩,
  ⟨614, 580, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range611Keys : erdos1011PriceS10A4L7Range611Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range611Domain 611 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range611Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range611Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range611 {R J : Nat}
    (hR : 611 ≤ R ∧ R < 615) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range611Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range611Keys erdos1011PriceS10A4L7Range611Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range611
