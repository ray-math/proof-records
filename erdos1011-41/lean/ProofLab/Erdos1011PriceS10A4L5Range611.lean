import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range611Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range611Table : List Erdos1011PriceWitness := [
  ⟨611, 1, 8, 8, 40⟩,
  ⟨611, 2, 8, 8, 40⟩,
  ⟨611, 32, 8, 8, 40⟩,
  ⟨611, 33, 8, 8, 64⟩,
  ⟨611, 34, 8, 8, 64⟩,
  ⟨611, 64, 8, 8, 40⟩,
  ⟨611, 65, 8, 8, 64⟩,
  ⟨611, 66, 8, 8, 64⟩,
  ⟨611, 96, 8, 8, 64⟩,
  ⟨611, 97, 8, 8, 72⟩,
  ⟨611, 98, 8, 8, 72⟩,
  ⟨611, 512, 8, 8, 40⟩,
  ⟨611, 513, 8, 8, 64⟩,
  ⟨611, 514, 8, 8, 64⟩,
  ⟨611, 544, 8, 8, 64⟩,
  ⟨611, 545, 8, 8, 72⟩,
  ⟨611, 546, 8, 8, 72⟩,
  ⟨611, 576, 8, 8, 64⟩,
  ⟨611, 577, 8, 8, 72⟩,
  ⟨611, 578, 8, 8, 72⟩,
  ⟨611, 608, 6, 8, 68⟩,
  ⟨611, 609, 6, 8, 60⟩,
  ⟨611, 610, 6, 8, 60⟩,
  ⟨612, 4, 8, 8, 32⟩,
  ⟨612, 32, 8, 8, 32⟩,
  ⟨612, 36, 8, 8, 48⟩,
  ⟨612, 64, 8, 8, 32⟩,
  ⟨612, 68, 8, 8, 48⟩,
  ⟨612, 96, 8, 8, 48⟩,
  ⟨612, 100, 8, 8, 48⟩,
  ⟨612, 512, 8, 8, 32⟩,
  ⟨612, 516, 8, 8, 48⟩,
  ⟨612, 544, 8, 8, 48⟩,
  ⟨612, 548, 8, 8, 48⟩,
  ⟨612, 576, 8, 8, 48⟩,
  ⟨612, 580, 8, 8, 48⟩,
  ⟨612, 608, 6, 8, 46⟩,
  ⟨612, 612, 0, 8, 32⟩,
  ⟨613, 1, 8, 6, 40⟩,
  ⟨613, 4, 8, 6, 40⟩,
  ⟨613, 5, 8, 8, 64⟩,
  ⟨613, 32, 8, 8, 40⟩,
  ⟨613, 33, 8, 8, 64⟩,
  ⟨613, 36, 8, 8, 64⟩,
  ⟨613, 37, 8, 8, 72⟩,
  ⟨613, 64, 8, 8, 40⟩,
  ⟨613, 65, 8, 8, 64⟩,
  ⟨613, 68, 8, 8, 64⟩,
  ⟨613, 69, 8, 8, 72⟩,
  ⟨613, 96, 8, 8, 64⟩,
  ⟨613, 97, 8, 8, 72⟩,
  ⟨613, 100, 8, 8, 72⟩,
  ⟨613, 101, 8, 8, 64⟩,
  ⟨613, 512, 8, 8, 40⟩,
  ⟨613, 513, 8, 8, 64⟩,
  ⟨613, 516, 8, 8, 64⟩,
  ⟨613, 517, 8, 8, 72⟩,
  ⟨613, 544, 8, 8, 64⟩,
  ⟨613, 545, 8, 8, 72⟩,
  ⟨613, 548, 8, 8, 72⟩,
  ⟨613, 549, 8, 8, 64⟩,
  ⟨613, 576, 8, 8, 64⟩,
  ⟨613, 577, 8, 8, 72⟩,
  ⟨613, 580, 8, 8, 72⟩,
  ⟨613, 581, 8, 8, 64⟩,
  ⟨613, 608, 6, 8, 64⟩,
  ⟨613, 609, 4, 8, 58⟩,
  ⟨613, 612, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range611Keys : erdos1011PriceS10A4L5Range611Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range611Domain 611 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range611Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range611Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range611 {R J : Nat}
    (hR : 611 ≤ R ∧ R < 614) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range611Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range611Keys erdos1011PriceS10A4L5Range611Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range611
