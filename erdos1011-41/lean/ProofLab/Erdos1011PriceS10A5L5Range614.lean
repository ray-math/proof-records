import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range614Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range614Table : List Erdos1011PriceWitness := [
  ⟨614, 2, 8, 8, 46⟩,
  ⟨614, 4, 8, 8, 46⟩,
  ⟨614, 32, 8, 8, 46⟩,
  ⟨614, 34, 8, 10, 72⟩,
  ⟨614, 36, 8, 10, 72⟩,
  ⟨614, 64, 8, 8, 46⟩,
  ⟨614, 66, 8, 10, 72⟩,
  ⟨614, 68, 8, 10, 72⟩,
  ⟨614, 96, 8, 10, 70⟩,
  ⟨614, 98, 8, 10, 80⟩,
  ⟨614, 100, 8, 10, 80⟩,
  ⟨614, 512, 8, 8, 46⟩,
  ⟨614, 514, 8, 10, 72⟩,
  ⟨614, 516, 8, 10, 72⟩,
  ⟨614, 544, 8, 10, 70⟩,
  ⟨614, 546, 8, 10, 80⟩,
  ⟨614, 548, 8, 10, 80⟩,
  ⟨614, 576, 8, 10, 70⟩,
  ⟨614, 578, 8, 10, 80⟩,
  ⟨614, 580, 8, 10, 80⟩,
  ⟨614, 608, 6, 10, 74⟩,
  ⟨614, 610, 6, 10, 68⟩,
  ⟨614, 612, 6, 10, 68⟩,
  ⟨615, 1, 8, 6, 48⟩,
  ⟨615, 2, 8, 8, 48⟩,
  ⟨615, 4, 8, 6, 48⟩,
  ⟨615, 5, 6, 8, 80⟩,
  ⟨615, 32, 8, 8, 48⟩,
  ⟨615, 33, 6, 8, 80⟩,
  ⟨615, 34, 6, 8, 80⟩,
  ⟨615, 36, 6, 8, 80⟩,
  ⟨615, 37, 6, 8, 96⟩,
  ⟨615, 64, 8, 8, 48⟩,
  ⟨615, 65, 6, 8, 80⟩,
  ⟨615, 66, 6, 8, 80⟩,
  ⟨615, 68, 6, 8, 80⟩,
  ⟨615, 69, 6, 8, 96⟩,
  ⟨615, 96, 6, 8, 80⟩,
  ⟨615, 97, 6, 10, 94⟩,
  ⟨615, 98, 6, 10, 92⟩,
  ⟨615, 100, 6, 10, 94⟩,
  ⟨615, 101, 6, 10, 96⟩,
  ⟨615, 512, 8, 8, 48⟩,
  ⟨615, 513, 6, 8, 80⟩,
  ⟨615, 514, 6, 8, 80⟩,
  ⟨615, 516, 6, 8, 80⟩,
  ⟨615, 517, 6, 8, 96⟩,
  ⟨615, 544, 6, 8, 80⟩,
  ⟨615, 545, 6, 10, 94⟩,
  ⟨615, 546, 6, 10, 92⟩,
  ⟨615, 548, 6, 10, 94⟩,
  ⟨615, 549, 6, 10, 96⟩,
  ⟨615, 576, 6, 8, 80⟩,
  ⟨615, 577, 6, 10, 94⟩,
  ⟨615, 578, 6, 10, 92⟩,
  ⟨615, 580, 6, 10, 94⟩,
  ⟨615, 581, 6, 10, 96⟩,
  ⟨615, 608, 6, 10, 92⟩,
  ⟨615, 609, 6, 10, 94⟩,
  ⟨615, 610, 4, 10, 92⟩,
  ⟨615, 612, 6, 10, 94⟩,
  ⟨615, 613, 6, 10, 84⟩,
  ⟨616, 8, 10, 8, 38⟩,
  ⟨616, 32, 10, 10, 40⟩,
  ⟨616, 40, 10, 10, 60⟩,
  ⟨616, 64, 10, 10, 40⟩,
  ⟨616, 72, 10, 10, 60⟩,
  ⟨616, 96, 8, 10, 58⟩,
  ⟨616, 104, 8, 10, 60⟩,
  ⟨616, 512, 10, 10, 40⟩,
  ⟨616, 520, 10, 10, 60⟩,
  ⟨616, 544, 8, 10, 58⟩,
  ⟨616, 552, 8, 10, 60⟩,
  ⟨616, 576, 8, 10, 58⟩,
  ⟨616, 584, 8, 10, 60⟩,
  ⟨616, 608, 6, 10, 52⟩,
  ⟨616, 616, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range614Keys : erdos1011PriceS10A5L5Range614Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range614Domain 614 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range614Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range614Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range614 {R J : Nat}
    (hR : 614 ≤ R ∧ R < 617) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range614Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range614Keys erdos1011PriceS10A5L5Range614Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range614
