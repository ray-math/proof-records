import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range710Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range710Table : List Erdos1011PriceWitness := [
  ⟨710, 2, 6, 6, 38⟩,
  ⟨710, 4, 6, 6, 38⟩,
  ⟨710, 64, 6, 6, 38⟩,
  ⟨710, 66, 6, 8, 58⟩,
  ⟨710, 68, 6, 6, 60⟩,
  ⟨710, 128, 6, 6, 38⟩,
  ⟨710, 130, 6, 8, 56⟩,
  ⟨710, 132, 6, 8, 58⟩,
  ⟨710, 512, 6, 8, 36⟩,
  ⟨710, 514, 6, 8, 56⟩,
  ⟨710, 516, 6, 8, 56⟩,
  ⟨710, 576, 6, 8, 56⟩,
  ⟨710, 578, 6, 8, 68⟩,
  ⟨710, 580, 6, 8, 68⟩,
  ⟨710, 640, 6, 8, 56⟩,
  ⟨710, 642, 6, 8, 66⟩,
  ⟨710, 644, 6, 8, 68⟩,
  ⟨711, 1, 6, 4, 40⟩,
  ⟨711, 2, 6, 6, 40⟩,
  ⟨711, 4, 6, 6, 40⟩,
  ⟨711, 5, 6, 6, 64⟩,
  ⟨711, 64, 6, 6, 40⟩,
  ⟨711, 65, 6, 6, 64⟩,
  ⟨711, 66, 6, 8, 66⟩,
  ⟨711, 68, 6, 6, 66⟩,
  ⟨711, 69, 6, 6, 80⟩,
  ⟨711, 128, 6, 4, 40⟩,
  ⟨711, 129, 6, 6, 66⟩,
  ⟨711, 130, 6, 6, 66⟩,
  ⟨711, 132, 6, 6, 64⟩,
  ⟨711, 133, 6, 6, 82⟩,
  ⟨711, 512, 6, 6, 40⟩,
  ⟨711, 513, 6, 6, 66⟩,
  ⟨711, 514, 4, 8, 62⟩,
  ⟨711, 516, 6, 8, 66⟩,
  ⟨711, 517, 4, 8, 78⟩,
  ⟨711, 576, 6, 8, 66⟩,
  ⟨711, 577, 4, 8, 78⟩,
  ⟨711, 578, 4, 8, 74⟩,
  ⟨711, 580, 4, 8, 78⟩,
  ⟨711, 581, 4, 8, 82⟩,
  ⟨711, 640, 6, 6, 66⟩,
  ⟨711, 641, 4, 8, 82⟩,
  ⟨711, 642, 4, 8, 74⟩,
  ⟨711, 644, 4, 8, 78⟩,
  ⟨711, 645, 4, 8, 86⟩,
  ⟨712, 8, 8, 6, 32⟩,
  ⟨712, 64, 8, 8, 32⟩,
  ⟨712, 72, 8, 8, 48⟩,
  ⟨712, 128, 8, 8, 32⟩,
  ⟨712, 136, 8, 8, 48⟩,
  ⟨712, 512, 8, 8, 32⟩,
  ⟨712, 520, 8, 8, 50⟩,
  ⟨712, 576, 6, 10, 50⟩,
  ⟨712, 584, 6, 10, 52⟩,
  ⟨712, 640, 6, 8, 52⟩,
  ⟨712, 648, 6, 10, 54⟩,
  ⟨713, 1, 8, 6, 38⟩,
  ⟨713, 8, 8, 6, 40⟩,
  ⟨713, 9, 6, 6, 62⟩,
  ⟨713, 64, 8, 8, 40⟩,
  ⟨713, 65, 6, 8, 62⟩,
  ⟨713, 72, 6, 8, 60⟩,
  ⟨713, 73, 6, 8, 68⟩,
  ⟨713, 128, 8, 6, 38⟩,
  ⟨713, 129, 8, 6, 64⟩,
  ⟨713, 136, 6, 6, 64⟩,
  ⟨713, 137, 6, 8, 72⟩,
  ⟨713, 512, 6, 8, 38⟩,
  ⟨713, 513, 6, 8, 58⟩,
  ⟨713, 520, 6, 8, 58⟩,
  ⟨713, 521, 6, 8, 66⟩,
  ⟨713, 576, 6, 8, 58⟩,
  ⟨713, 577, 6, 8, 68⟩,
  ⟨713, 584, 4, 10, 66⟩,
  ⟨713, 585, 4, 10, 64⟩,
  ⟨713, 640, 6, 8, 58⟩,
  ⟨713, 641, 6, 8, 70⟩,
  ⟨713, 648, 6, 8, 68⟩,
  ⟨713, 649, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range710Keys : erdos1011PriceS10A5L9Range710Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range710Domain 710 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range710Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range710Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range710 {R J : Nat}
    (hR : 710 ≤ R ∧ R < 714) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range710Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range710Keys erdos1011PriceS10A5L9Range710Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range710
