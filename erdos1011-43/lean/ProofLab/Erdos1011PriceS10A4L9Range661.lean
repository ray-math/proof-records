import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range661Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 8, 6, 38⟩,
  ⟨661, 4, 8, 6, 38⟩,
  ⟨661, 5, 8, 6, 60⟩,
  ⟨661, 16, 8, 6, 40⟩,
  ⟨661, 17, 8, 6, 62⟩,
  ⟨661, 20, 8, 6, 64⟩,
  ⟨661, 21, 8, 6, 72⟩,
  ⟨661, 128, 8, 6, 40⟩,
  ⟨661, 129, 8, 6, 64⟩,
  ⟨661, 132, 8, 6, 62⟩,
  ⟨661, 133, 8, 6, 72⟩,
  ⟨661, 144, 8, 6, 64⟩,
  ⟨661, 145, 8, 6, 72⟩,
  ⟨661, 148, 8, 6, 72⟩,
  ⟨661, 149, 8, 8, 64⟩,
  ⟨661, 512, 6, 8, 36⟩,
  ⟨661, 513, 6, 8, 56⟩,
  ⟨661, 516, 6, 8, 56⟩,
  ⟨661, 517, 6, 8, 64⟩,
  ⟨661, 528, 6, 8, 54⟩,
  ⟨661, 529, 4, 8, 62⟩,
  ⟨661, 532, 4, 8, 62⟩,
  ⟨661, 533, 4, 8, 58⟩,
  ⟨661, 640, 6, 8, 54⟩,
  ⟨661, 641, 4, 8, 62⟩,
  ⟨661, 644, 4, 8, 62⟩,
  ⟨661, 645, 4, 8, 58⟩,
  ⟨661, 656, 4, 8, 56⟩,
  ⟨661, 657, 4, 8, 52⟩,
  ⟨661, 660, 4, 8, 52⟩,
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
  ⟨662, 514, 6, 8, 54⟩,
  ⟨662, 516, 6, 8, 58⟩,
  ⟨662, 528, 6, 8, 58⟩,
  ⟨662, 530, 6, 8, 62⟩,
  ⟨662, 532, 6, 8, 66⟩,
  ⟨662, 640, 6, 8, 56⟩,
  ⟨662, 642, 4, 8, 60⟩,
  ⟨662, 644, 6, 8, 64⟩,
  ⟨662, 656, 6, 8, 64⟩,
  ⟨662, 658, 4, 8, 56⟩,
  ⟨662, 660, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L9Range661Keys : erdos1011PriceS10A4L9Range661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range661Domain 661 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 663) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range661Keys erdos1011PriceS10A4L9Range661Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range661
