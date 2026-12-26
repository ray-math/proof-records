import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range666Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range666Table : List Erdos1011PriceWitness := [
  ⟨666, 2, 8, 6, 38⟩,
  ⟨666, 8, 8, 6, 40⟩,
  ⟨666, 10, 8, 8, 64⟩,
  ⟨666, 16, 8, 8, 40⟩,
  ⟨666, 18, 8, 8, 64⟩,
  ⟨666, 128, 8, 8, 40⟩,
  ⟨666, 130, 8, 8, 64⟩,
  ⟨666, 136, 8, 8, 64⟩,
  ⟨666, 138, 8, 8, 72⟩,
  ⟨666, 144, 6, 8, 64⟩,
  ⟨666, 146, 6, 8, 72⟩,
  ⟨666, 512, 8, 8, 40⟩,
  ⟨666, 514, 8, 8, 64⟩,
  ⟨666, 520, 8, 8, 64⟩,
  ⟨666, 522, 8, 8, 72⟩,
  ⟨666, 528, 6, 8, 64⟩,
  ⟨666, 530, 6, 8, 72⟩,
  ⟨666, 640, 6, 8, 58⟩,
  ⟨666, 642, 6, 8, 66⟩,
  ⟨666, 648, 6, 8, 64⟩,
  ⟨666, 650, 6, 8, 60⟩,
  ⟨666, 656, 6, 8, 62⟩,
  ⟨666, 658, 6, 8, 58⟩,
  ⟨667, 1, 6, 6, 48⟩,
  ⟨667, 2, 8, 6, 46⟩,
  ⟨667, 8, 8, 6, 46⟩,
  ⟨667, 9, 6, 6, 74⟩,
  ⟨667, 10, 6, 6, 76⟩,
  ⟨667, 16, 6, 6, 48⟩,
  ⟨667, 17, 6, 8, 72⟩,
  ⟨667, 18, 6, 6, 74⟩,
  ⟨667, 128, 6, 8, 46⟩,
  ⟨667, 129, 6, 8, 70⟩,
  ⟨667, 130, 6, 8, 72⟩,
  ⟨667, 136, 6, 8, 72⟩,
  ⟨667, 137, 6, 8, 84⟩,
  ⟨667, 138, 6, 8, 86⟩,
  ⟨667, 144, 6, 8, 70⟩,
  ⟨667, 145, 6, 8, 82⟩,
  ⟨667, 146, 6, 8, 84⟩,
  ⟨667, 512, 6, 8, 46⟩,
  ⟨667, 513, 6, 8, 70⟩,
  ⟨667, 514, 6, 8, 72⟩,
  ⟨667, 520, 6, 8, 72⟩,
  ⟨667, 521, 6, 8, 84⟩,
  ⟨667, 522, 6, 8, 86⟩,
  ⟨667, 528, 6, 8, 70⟩,
  ⟨667, 529, 6, 8, 82⟩,
  ⟨667, 530, 6, 8, 84⟩,
  ⟨667, 640, 6, 8, 68⟩,
  ⟨667, 641, 4, 8, 78⟩,
  ⟨667, 642, 6, 8, 82⟩,
  ⟨667, 648, 6, 8, 82⟩,
  ⟨667, 649, 4, 8, 78⟩,
  ⟨667, 650, 4, 8, 84⟩,
  ⟨667, 656, 4, 8, 78⟩,
  ⟨667, 657, 4, 8, 72⟩,
  ⟨667, 658, 4, 8, 78⟩,
  ⟨668, 4, 8, 6, 40⟩,
  ⟨668, 8, 8, 8, 40⟩,
  ⟨668, 16, 8, 6, 40⟩,
  ⟨668, 20, 8, 8, 64⟩,
  ⟨668, 128, 8, 8, 40⟩,
  ⟨668, 132, 8, 8, 64⟩,
  ⟨668, 136, 6, 8, 62⟩,
  ⟨668, 144, 8, 8, 64⟩,
  ⟨668, 148, 6, 8, 72⟩,
  ⟨668, 512, 8, 8, 40⟩,
  ⟨668, 516, 8, 8, 64⟩,
  ⟨668, 520, 6, 8, 62⟩,
  ⟨668, 528, 8, 8, 64⟩,
  ⟨668, 532, 6, 8, 72⟩,
  ⟨668, 640, 6, 8, 62⟩,
  ⟨668, 644, 6, 8, 68⟩,
  ⟨668, 648, 6, 8, 64⟩,
  ⟨668, 656, 6, 8, 68⟩,
  ⟨668, 660, 6, 8, 62⟩]

theorem erdos1011PriceS10A4L7Range666Keys : erdos1011PriceS10A4L7Range666Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range666Domain 666 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range666Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range666Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range666 {R J : Nat}
    (hR : 666 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range666Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range666Keys erdos1011PriceS10A4L7Range666Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range666
