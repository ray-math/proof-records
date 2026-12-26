import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange614Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange614Table : List Erdos1011PriceWitness := [
  ⟨614, 2, 8, 8, 46⟩,
  ⟨614, 4, 8, 8, 46⟩,
  ⟨614, 32, 8, 8, 46⟩,
  ⟨614, 34, 8, 10, 72⟩,
  ⟨614, 36, 8, 10, 72⟩,
  ⟨614, 64, 8, 8, 46⟩,
  ⟨614, 66, 8, 10, 72⟩,
  ⟨614, 68, 8, 10, 72⟩,
  ⟨614, 96, 8, 10, 72⟩,
  ⟨614, 98, 8, 10, 86⟩,
  ⟨614, 100, 8, 10, 86⟩,
  ⟨614, 512, 8, 8, 46⟩,
  ⟨614, 514, 8, 10, 72⟩,
  ⟨614, 516, 8, 10, 72⟩,
  ⟨614, 544, 8, 10, 72⟩,
  ⟨614, 546, 8, 10, 86⟩,
  ⟨614, 548, 8, 10, 86⟩,
  ⟨614, 576, 8, 10, 72⟩,
  ⟨614, 578, 8, 10, 86⟩,
  ⟨614, 580, 8, 10, 86⟩,
  ⟨614, 608, 6, 12, 82⟩,
  ⟨614, 610, 6, 12, 82⟩,
  ⟨614, 612, 6, 12, 82⟩,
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
  ⟨615, 97, 6, 10, 96⟩,
  ⟨615, 98, 6, 10, 96⟩,
  ⟨615, 100, 6, 10, 96⟩,
  ⟨615, 101, 6, 10, 102⟩,
  ⟨615, 512, 8, 8, 48⟩,
  ⟨615, 513, 6, 8, 80⟩,
  ⟨615, 514, 6, 8, 80⟩,
  ⟨615, 516, 6, 8, 80⟩,
  ⟨615, 517, 6, 8, 96⟩,
  ⟨615, 544, 6, 8, 80⟩,
  ⟨615, 545, 6, 10, 96⟩,
  ⟨615, 546, 6, 10, 96⟩,
  ⟨615, 548, 6, 10, 96⟩,
  ⟨615, 549, 6, 10, 102⟩,
  ⟨615, 576, 6, 8, 80⟩,
  ⟨615, 577, 6, 10, 96⟩,
  ⟨615, 578, 6, 10, 96⟩,
  ⟨615, 580, 6, 10, 96⟩,
  ⟨615, 581, 6, 10, 102⟩,
  ⟨615, 608, 6, 10, 96⟩,
  ⟨615, 609, 6, 12, 104⟩,
  ⟨615, 610, 4, 12, 104⟩,
  ⟨615, 612, 6, 12, 104⟩,
  ⟨615, 613, 6, 12, 100⟩,
  ⟨616, 8, 10, 8, 38⟩,
  ⟨616, 32, 10, 10, 40⟩,
  ⟨616, 40, 10, 10, 60⟩,
  ⟨616, 64, 10, 10, 40⟩,
  ⟨616, 72, 10, 10, 60⟩,
  ⟨616, 96, 8, 12, 62⟩,
  ⟨616, 104, 8, 12, 66⟩,
  ⟨616, 512, 10, 10, 40⟩,
  ⟨616, 520, 10, 10, 60⟩,
  ⟨616, 544, 8, 12, 62⟩,
  ⟨616, 552, 8, 12, 66⟩,
  ⟨616, 576, 8, 12, 62⟩,
  ⟨616, 584, 8, 12, 66⟩,
  ⟨616, 608, 6, 12, 64⟩,
  ⟨616, 616, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange614Keys : erdos1011PriceS10A7L5EdgeRange614Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange614Domain 614 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange614Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange614Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange614 {R J : Nat}
    (hR : 614 ≤ R ∧ R < 617) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange614Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange614Keys erdos1011PriceS10A7L5EdgeRange614Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange614
