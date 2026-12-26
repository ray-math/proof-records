import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range727Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range727Table : List Erdos1011PriceWitness := [
  ⟨727, 1, 6, 4, 46⟩,
  ⟨727, 2, 6, 6, 46⟩,
  ⟨727, 4, 6, 4, 46⟩,
  ⟨727, 5, 5, 6, 76⟩,
  ⟨727, 16, 6, 2, 44⟩,
  ⟨727, 17, 6, 4, 74⟩,
  ⟨727, 18, 4, 6, 72⟩,
  ⟨727, 20, 6, 4, 76⟩,
  ⟨727, 21, 4, 6, 92⟩,
  ⟨727, 64, 6, 4, 46⟩,
  ⟨727, 65, 5, 6, 76⟩,
  ⟨727, 66, 4, 6, 72⟩,
  ⟨727, 68, 5, 6, 76⟩,
  ⟨727, 69, 4, 6, 90⟩,
  ⟨727, 80, 6, 4, 76⟩,
  ⟨727, 81, 4, 6, 92⟩,
  ⟨727, 82, 4, 6, 88⟩,
  ⟨727, 84, 4, 6, 94⟩,
  ⟨727, 85, 4, 6, 100⟩,
  ⟨727, 128, 6, 4, 46⟩,
  ⟨727, 129, 5, 6, 78⟩,
  ⟨727, 130, 4, 6, 72⟩,
  ⟨727, 132, 5, 6, 76⟩,
  ⟨727, 133, 4, 6, 94⟩,
  ⟨727, 144, 6, 4, 74⟩,
  ⟨727, 145, 4, 6, 94⟩,
  ⟨727, 146, 4, 6, 86⟩,
  ⟨727, 148, 4, 6, 92⟩,
  ⟨727, 149, 4, 6, 102⟩,
  ⟨727, 512, 6, 6, 46⟩,
  ⟨727, 513, 4, 6, 72⟩,
  ⟨727, 514, 4, 8, 66⟩,
  ⟨727, 516, 4, 6, 72⟩,
  ⟨727, 517, 4, 8, 86⟩,
  ⟨727, 528, 4, 6, 72⟩,
  ⟨727, 529, 4, 6, 86⟩,
  ⟨727, 530, 4, 8, 82⟩,
  ⟨727, 532, 4, 6, 88⟩,
  ⟨727, 533, 4, 8, 94⟩,
  ⟨727, 576, 4, 6, 72⟩,
  ⟨727, 577, 4, 8, 86⟩,
  ⟨727, 578, 3, 8, 82⟩,
  ⟨727, 580, 4, 8, 86⟩,
  ⟨727, 581, 4, 8, 92⟩,
  ⟨727, 592, 4, 6, 88⟩,
  ⟨727, 593, 4, 8, 94⟩,
  ⟨727, 594, 3, 8, 91⟩,
  ⟨727, 596, 4, 8, 96⟩,
  ⟨727, 597, 4, 8, 96⟩,
  ⟨727, 640, 4, 6, 72⟩,
  ⟨727, 641, 4, 8, 88⟩,
  ⟨727, 642, 3, 8, 80⟩,
  ⟨727, 644, 4, 8, 86⟩,
  ⟨727, 645, 4, 8, 96⟩,
  ⟨727, 656, 4, 6, 86⟩,
  ⟨727, 657, 4, 8, 96⟩,
  ⟨727, 658, 3, 8, 87⟩,
  ⟨727, 660, 4, 8, 94⟩,
  ⟨727, 661, 4, 8, 98⟩,
  ⟨728, 8, 6, 6, 40⟩,
  ⟨728, 16, 8, 6, 38⟩,
  ⟨728, 64, 8, 6, 38⟩,
  ⟨728, 72, 6, 6, 60⟩,
  ⟨728, 80, 6, 8, 62⟩,
  ⟨728, 128, 6, 6, 40⟩,
  ⟨728, 136, 6, 8, 58⟩,
  ⟨728, 144, 6, 6, 60⟩,
  ⟨728, 512, 6, 8, 36⟩,
  ⟨728, 520, 6, 8, 56⟩,
  ⟨728, 528, 6, 8, 56⟩,
  ⟨728, 576, 6, 8, 56⟩,
  ⟨728, 584, 6, 8, 66⟩,
  ⟨728, 592, 6, 8, 70⟩,
  ⟨728, 640, 6, 8, 56⟩,
  ⟨728, 648, 4, 10, 66⟩,
  ⟨728, 656, 6, 8, 66⟩]

theorem erdos1011PriceS10A5L9Range727Keys : erdos1011PriceS10A5L9Range727Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range727Domain 727 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range727Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range727Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range727 {R J : Nat}
    (hR : 727 ≤ R ∧ R < 729) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range727Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range727Keys erdos1011PriceS10A5L9Range727Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range727
