import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range666Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range666Table : List Erdos1011PriceWitness := [
  ⟨666, 2, 8, 6, 38⟩,
  ⟨666, 8, 8, 6, 38⟩,
  ⟨666, 10, 8, 6, 64⟩,
  ⟨666, 16, 8, 8, 40⟩,
  ⟨666, 18, 6, 8, 62⟩,
  ⟨666, 128, 8, 6, 40⟩,
  ⟨666, 130, 6, 6, 62⟩,
  ⟨666, 136, 6, 6, 64⟩,
  ⟨666, 138, 6, 8, 72⟩,
  ⟨666, 144, 6, 8, 60⟩,
  ⟨666, 146, 6, 8, 68⟩,
  ⟨666, 512, 6, 8, 38⟩,
  ⟨666, 514, 6, 8, 58⟩,
  ⟨666, 520, 6, 8, 58⟩,
  ⟨666, 522, 6, 8, 70⟩,
  ⟨666, 528, 6, 8, 58⟩,
  ⟨666, 530, 6, 8, 68⟩,
  ⟨666, 640, 6, 8, 58⟩,
  ⟨666, 642, 6, 8, 66⟩,
  ⟨666, 648, 6, 8, 68⟩,
  ⟨666, 650, 6, 10, 68⟩,
  ⟨666, 656, 4, 10, 66⟩,
  ⟨666, 658, 4, 10, 64⟩,
  ⟨667, 1, 6, 6, 42⟩,
  ⟨667, 2, 6, 6, 42⟩,
  ⟨667, 8, 6, 6, 42⟩,
  ⟨667, 9, 6, 6, 66⟩,
  ⟨667, 10, 6, 6, 70⟩,
  ⟨667, 16, 6, 6, 42⟩,
  ⟨667, 17, 6, 6, 68⟩,
  ⟨667, 18, 6, 6, 68⟩,
  ⟨667, 128, 6, 4, 42⟩,
  ⟨667, 129, 6, 6, 68⟩,
  ⟨667, 130, 6, 6, 66⟩,
  ⟨667, 136, 6, 6, 66⟩,
  ⟨667, 137, 6, 6, 82⟩,
  ⟨667, 138, 6, 6, 84⟩,
  ⟨667, 144, 6, 6, 66⟩,
  ⟨667, 145, 6, 8, 82⟩,
  ⟨667, 146, 6, 6, 80⟩,
  ⟨667, 512, 6, 8, 40⟩,
  ⟨667, 513, 6, 8, 66⟩,
  ⟨667, 514, 6, 8, 66⟩,
  ⟨667, 520, 6, 8, 66⟩,
  ⟨667, 521, 4, 8, 76⟩,
  ⟨667, 522, 4, 8, 80⟩,
  ⟨667, 528, 4, 8, 64⟩,
  ⟨667, 529, 4, 8, 74⟩,
  ⟨667, 530, 4, 8, 74⟩,
  ⟨667, 640, 6, 8, 66⟩,
  ⟨667, 641, 4, 8, 80⟩,
  ⟨667, 642, 4, 8, 78⟩,
  ⟨667, 648, 4, 8, 78⟩,
  ⟨667, 649, 4, 8, 82⟩,
  ⟨667, 650, 4, 8, 84⟩,
  ⟨667, 656, 4, 8, 74⟩,
  ⟨667, 657, 4, 8, 80⟩,
  ⟨667, 658, 4, 8, 76⟩,
  ⟨668, 4, 8, 6, 38⟩,
  ⟨668, 8, 6, 8, 38⟩,
  ⟨668, 16, 6, 6, 40⟩,
  ⟨668, 20, 6, 8, 60⟩,
  ⟨668, 128, 8, 6, 38⟩,
  ⟨668, 132, 6, 6, 60⟩,
  ⟨668, 136, 6, 8, 58⟩,
  ⟨668, 144, 6, 6, 58⟩,
  ⟨668, 148, 6, 8, 68⟩,
  ⟨668, 512, 6, 8, 38⟩,
  ⟨668, 516, 6, 8, 58⟩,
  ⟨668, 520, 6, 8, 58⟩,
  ⟨668, 528, 6, 8, 58⟩,
  ⟨668, 532, 6, 8, 70⟩,
  ⟨668, 640, 6, 8, 58⟩,
  ⟨668, 644, 6, 8, 68⟩,
  ⟨668, 648, 6, 10, 68⟩,
  ⟨668, 656, 6, 8, 66⟩,
  ⟨668, 660, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range666Keys : erdos1011PriceS10A5L9Range666Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range666Domain 666 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range666Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range666Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range666 {R J : Nat}
    (hR : 666 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range666Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range666Keys erdos1011PriceS10A5L9Range666Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range666
