import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range602Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range602Table : List Erdos1011PriceWitness := [
  ⟨602, 2, 8, 6, 40⟩,
  ⟨602, 8, 8, 6, 42⟩,
  ⟨602, 10, 8, 8, 66⟩,
  ⟨602, 16, 8, 6, 42⟩,
  ⟨602, 18, 8, 6, 64⟩,
  ⟨602, 64, 8, 6, 40⟩,
  ⟨602, 66, 8, 6, 62⟩,
  ⟨602, 72, 8, 6, 64⟩,
  ⟨602, 74, 8, 8, 74⟩,
  ⟨602, 80, 8, 8, 66⟩,
  ⟨602, 82, 8, 8, 74⟩,
  ⟨602, 512, 6, 8, 38⟩,
  ⟨602, 514, 6, 8, 58⟩,
  ⟨602, 520, 6, 8, 58⟩,
  ⟨602, 522, 6, 10, 68⟩,
  ⟨602, 528, 6, 8, 58⟩,
  ⟨602, 530, 6, 8, 66⟩,
  ⟨602, 576, 6, 8, 58⟩,
  ⟨602, 578, 6, 8, 66⟩,
  ⟨602, 584, 6, 8, 66⟩,
  ⟨602, 586, 6, 10, 66⟩,
  ⟨602, 592, 6, 10, 68⟩,
  ⟨602, 594, 6, 10, 66⟩,
  ⟨603, 1, 6, 6, 42⟩,
  ⟨603, 2, 6, 6, 42⟩,
  ⟨603, 8, 6, 6, 42⟩,
  ⟨603, 9, 6, 6, 68⟩,
  ⟨603, 10, 6, 6, 70⟩,
  ⟨603, 16, 6, 6, 42⟩,
  ⟨603, 17, 6, 6, 68⟩,
  ⟨603, 18, 6, 6, 66⟩,
  ⟨603, 64, 6, 4, 42⟩,
  ⟨603, 65, 6, 6, 66⟩,
  ⟨603, 66, 6, 6, 66⟩,
  ⟨603, 72, 6, 6, 66⟩,
  ⟨603, 73, 6, 6, 80⟩,
  ⟨603, 74, 6, 6, 84⟩,
  ⟨603, 80, 6, 6, 68⟩,
  ⟨603, 81, 6, 8, 82⟩,
  ⟨603, 82, 6, 6, 82⟩,
  ⟨603, 512, 6, 8, 40⟩,
  ⟨603, 513, 4, 8, 64⟩,
  ⟨603, 514, 6, 8, 66⟩,
  ⟨603, 520, 6, 8, 66⟩,
  ⟨603, 521, 4, 8, 74⟩,
  ⟨603, 522, 4, 8, 80⟩,
  ⟨603, 528, 6, 8, 66⟩,
  ⟨603, 529, 4, 8, 74⟩,
  ⟨603, 530, 4, 8, 76⟩,
  ⟨603, 576, 6, 8, 66⟩,
  ⟨603, 577, 4, 8, 74⟩,
  ⟨603, 578, 4, 8, 78⟩,
  ⟨603, 584, 4, 8, 78⟩,
  ⟨603, 585, 4, 8, 76⟩,
  ⟨603, 586, 4, 8, 84⟩,
  ⟨603, 592, 4, 8, 80⟩,
  ⟨603, 593, 4, 8, 80⟩,
  ⟨603, 594, 4, 8, 82⟩,
  ⟨604, 4, 8, 6, 40⟩,
  ⟨604, 8, 6, 8, 40⟩,
  ⟨604, 16, 8, 6, 38⟩,
  ⟨604, 20, 6, 6, 64⟩,
  ⟨604, 64, 8, 4, 38⟩,
  ⟨604, 68, 6, 6, 62⟩,
  ⟨604, 72, 6, 8, 60⟩,
  ⟨604, 80, 8, 6, 62⟩,
  ⟨604, 84, 6, 8, 72⟩,
  ⟨604, 512, 6, 8, 40⟩,
  ⟨604, 516, 6, 8, 60⟩,
  ⟨604, 520, 6, 10, 58⟩,
  ⟨604, 528, 6, 8, 60⟩,
  ⟨604, 532, 6, 8, 70⟩,
  ⟨604, 576, 6, 8, 60⟩,
  ⟨604, 580, 6, 8, 68⟩,
  ⟨604, 584, 6, 10, 68⟩,
  ⟨604, 592, 6, 8, 70⟩,
  ⟨604, 596, 6, 10, 70⟩]

theorem erdos1011PriceS10A5L9Range602Keys : erdos1011PriceS10A5L9Range602Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range602Domain 602 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range602Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range602Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range602 {R J : Nat}
    (hR : 602 ≤ R ∧ R < 605) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range602Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range602Keys erdos1011PriceS10A5L9Range602Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range602
