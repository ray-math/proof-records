import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range590Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range590Table : List Erdos1011PriceWitness := [
  ⟨590, 2, 8, 6, 38⟩,
  ⟨590, 4, 6, 8, 38⟩,
  ⟨590, 8, 6, 6, 40⟩,
  ⟨590, 10, 6, 8, 60⟩,
  ⟨590, 64, 8, 6, 38⟩,
  ⟨590, 66, 6, 6, 60⟩,
  ⟨590, 68, 6, 8, 58⟩,
  ⟨590, 72, 6, 6, 58⟩,
  ⟨590, 74, 6, 8, 68⟩,
  ⟨590, 512, 6, 8, 38⟩,
  ⟨590, 514, 6, 8, 58⟩,
  ⟨590, 516, 6, 8, 58⟩,
  ⟨590, 520, 6, 8, 58⟩,
  ⟨590, 522, 6, 8, 70⟩,
  ⟨590, 576, 6, 8, 58⟩,
  ⟨590, 578, 6, 8, 68⟩,
  ⟨590, 580, 6, 10, 68⟩,
  ⟨590, 584, 6, 8, 66⟩,
  ⟨590, 586, 6, 10, 68⟩,
  ⟨591, 1, 6, 6, 36⟩,
  ⟨591, 2, 6, 6, 36⟩,
  ⟨591, 4, 6, 6, 36⟩,
  ⟨591, 5, 6, 6, 64⟩,
  ⟨591, 8, 6, 6, 36⟩,
  ⟨591, 9, 6, 6, 62⟩,
  ⟨591, 10, 6, 6, 64⟩,
  ⟨591, 64, 6, 4, 36⟩,
  ⟨591, 65, 6, 6, 60⟩,
  ⟨591, 66, 6, 6, 62⟩,
  ⟨591, 68, 6, 6, 62⟩,
  ⟨591, 69, 6, 8, 78⟩,
  ⟨591, 72, 6, 6, 60⟩,
  ⟨591, 73, 6, 6, 74⟩,
  ⟨591, 74, 6, 8, 78⟩,
  ⟨591, 512, 6, 6, 36⟩,
  ⟨591, 513, 6, 6, 64⟩,
  ⟨591, 514, 6, 8, 64⟩,
  ⟨591, 516, 6, 8, 64⟩,
  ⟨591, 517, 4, 8, 78⟩,
  ⟨591, 520, 6, 6, 64⟩,
  ⟨591, 521, 4, 8, 80⟩,
  ⟨591, 522, 4, 8, 78⟩,
  ⟨591, 576, 6, 6, 62⟩,
  ⟨591, 577, 6, 8, 78⟩,
  ⟨591, 578, 4, 8, 78⟩,
  ⟨591, 580, 4, 8, 78⟩,
  ⟨591, 581, 4, 8, 84⟩,
  ⟨591, 584, 6, 8, 78⟩,
  ⟨591, 585, 4, 8, 82⟩,
  ⟨591, 586, 4, 8, 84⟩,
  ⟨592, 16, 10, 6, 28⟩,
  ⟨592, 64, 10, 6, 28⟩,
  ⟨592, 80, 10, 8, 36⟩,
  ⟨592, 512, 6, 10, 26⟩,
  ⟨592, 528, 6, 10, 34⟩,
  ⟨592, 576, 6, 10, 34⟩,
  ⟨592, 592, 0, 10, 30⟩,
  ⟨593, 1, 8, 8, 36⟩,
  ⟨593, 16, 8, 6, 34⟩,
  ⟨593, 17, 8, 8, 52⟩,
  ⟨593, 64, 8, 6, 36⟩,
  ⟨593, 65, 8, 8, 52⟩,
  ⟨593, 80, 8, 8, 52⟩,
  ⟨593, 81, 8, 8, 52⟩,
  ⟨593, 512, 6, 10, 34⟩,
  ⟨593, 513, 6, 10, 46⟩,
  ⟨593, 528, 6, 8, 50⟩,
  ⟨593, 529, 6, 10, 50⟩,
  ⟨593, 576, 6, 10, 48⟩,
  ⟨593, 577, 6, 10, 48⟩,
  ⟨593, 592, 6, 10, 52⟩,
  ⟨593, 593, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range590Keys : erdos1011PriceS10A5L9Range590Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range590Domain 590 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range590Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range590Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range590 {R J : Nat}
    (hR : 590 ≤ R ∧ R < 594) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range590Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range590Keys erdos1011PriceS10A5L9Range590Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range590
