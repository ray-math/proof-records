import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range661Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 8, 6, 42⟩,
  ⟨661, 4, 8, 6, 42⟩,
  ⟨661, 5, 8, 6, 64⟩,
  ⟨661, 16, 8, 6, 44⟩,
  ⟨661, 17, 8, 6, 66⟩,
  ⟨661, 20, 8, 6, 68⟩,
  ⟨661, 21, 8, 6, 76⟩,
  ⟨661, 128, 8, 6, 44⟩,
  ⟨661, 129, 8, 6, 68⟩,
  ⟨661, 132, 8, 6, 66⟩,
  ⟨661, 133, 8, 6, 76⟩,
  ⟨661, 144, 8, 6, 68⟩,
  ⟨661, 145, 8, 6, 76⟩,
  ⟨661, 148, 8, 6, 76⟩,
  ⟨661, 149, 8, 8, 68⟩,
  ⟨661, 512, 6, 10, 38⟩,
  ⟨661, 513, 6, 8, 60⟩,
  ⟨661, 516, 6, 8, 60⟩,
  ⟨661, 517, 6, 8, 68⟩,
  ⟨661, 528, 6, 10, 58⟩,
  ⟨661, 529, 4, 8, 68⟩,
  ⟨661, 532, 4, 10, 68⟩,
  ⟨661, 533, 4, 10, 66⟩,
  ⟨661, 640, 6, 10, 58⟩,
  ⟨661, 641, 4, 10, 68⟩,
  ⟨661, 644, 4, 8, 68⟩,
  ⟨661, 645, 4, 10, 66⟩,
  ⟨661, 656, 4, 10, 62⟩,
  ⟨661, 657, 4, 10, 60⟩,
  ⟨661, 660, 4, 10, 60⟩,
  ⟨661, 661, 0, 10, 50⟩,
  ⟨662, 2, 8, 8, 40⟩,
  ⟨662, 4, 8, 6, 38⟩,
  ⟨662, 16, 8, 6, 38⟩,
  ⟨662, 18, 6, 8, 62⟩,
  ⟨662, 20, 8, 6, 64⟩,
  ⟨662, 128, 8, 6, 40⟩,
  ⟨662, 130, 6, 8, 60⟩,
  ⟨662, 132, 6, 6, 64⟩,
  ⟨662, 144, 6, 6, 62⟩,
  ⟨662, 146, 6, 8, 68⟩,
  ⟨662, 148, 6, 8, 72⟩,
  ⟨662, 512, 6, 8, 38⟩,
  ⟨662, 514, 6, 8, 58⟩,
  ⟨662, 516, 6, 8, 58⟩,
  ⟨662, 528, 6, 8, 58⟩,
  ⟨662, 530, 6, 8, 68⟩,
  ⟨662, 532, 6, 8, 70⟩,
  ⟨662, 640, 6, 8, 58⟩,
  ⟨662, 642, 4, 10, 66⟩,
  ⟨662, 644, 6, 8, 68⟩,
  ⟨662, 656, 6, 8, 66⟩,
  ⟨662, 658, 4, 10, 64⟩,
  ⟨662, 660, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range661Keys : erdos1011PriceS10A5L9Range661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range661Domain 661 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 663) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range661Keys erdos1011PriceS10A5L9Range661Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range661
