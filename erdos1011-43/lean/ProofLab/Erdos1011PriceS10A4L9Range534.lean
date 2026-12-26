import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range534Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range534Table : List Erdos1011PriceWitness := [
  ⟨534, 2, 8, 8, 32⟩,
  ⟨534, 4, 8, 6, 32⟩,
  ⟨534, 16, 8, 6, 30⟩,
  ⟨534, 18, 8, 8, 48⟩,
  ⟨534, 20, 8, 8, 48⟩,
  ⟨534, 512, 8, 8, 32⟩,
  ⟨534, 514, 6, 8, 42⟩,
  ⟨534, 516, 6, 8, 46⟩,
  ⟨534, 528, 6, 8, 48⟩,
  ⟨534, 530, 6, 8, 44⟩,
  ⟨534, 532, 6, 8, 48⟩,
  ⟨535, 1, 8, 6, 40⟩,
  ⟨535, 2, 6, 8, 40⟩,
  ⟨535, 4, 8, 6, 38⟩,
  ⟨535, 5, 6, 6, 64⟩,
  ⟨535, 16, 8, 4, 38⟩,
  ⟨535, 17, 6, 6, 62⟩,
  ⟨535, 18, 6, 8, 60⟩,
  ⟨535, 20, 8, 6, 62⟩,
  ⟨535, 21, 6, 8, 72⟩,
  ⟨535, 512, 6, 8, 40⟩,
  ⟨535, 513, 6, 8, 58⟩,
  ⟨535, 514, 6, 8, 54⟩,
  ⟨535, 516, 6, 8, 60⟩,
  ⟨535, 517, 6, 8, 66⟩,
  ⟨535, 528, 6, 8, 60⟩,
  ⟨535, 529, 6, 8, 66⟩,
  ⟨535, 530, 6, 8, 62⟩,
  ⟨535, 532, 6, 8, 68⟩,
  ⟨535, 533, 6, 8, 62⟩,
  ⟨536, 8, 8, 8, 24⟩,
  ⟨536, 16, 8, 8, 24⟩,
  ⟨536, 512, 8, 8, 24⟩,
  ⟨536, 520, 8, 8, 32⟩,
  ⟨536, 528, 8, 8, 32⟩,
  ⟨537, 1, 8, 6, 32⟩,
  ⟨537, 8, 8, 8, 32⟩,
  ⟨537, 9, 8, 8, 48⟩,
  ⟨537, 16, 8, 8, 32⟩,
  ⟨537, 17, 8, 8, 48⟩,
  ⟨537, 512, 8, 8, 32⟩,
  ⟨537, 513, 8, 8, 48⟩,
  ⟨537, 520, 6, 8, 46⟩,
  ⟨537, 521, 6, 8, 46⟩,
  ⟨537, 528, 6, 8, 48⟩,
  ⟨537, 529, 6, 8, 48⟩,
  ⟨538, 2, 8, 6, 30⟩,
  ⟨538, 8, 8, 6, 32⟩,
  ⟨538, 10, 8, 8, 48⟩,
  ⟨538, 16, 8, 8, 32⟩,
  ⟨538, 18, 8, 8, 48⟩,
  ⟨538, 512, 8, 8, 32⟩,
  ⟨538, 514, 6, 8, 48⟩,
  ⟨538, 520, 6, 8, 46⟩,
  ⟨538, 522, 6, 8, 48⟩,
  ⟨538, 528, 6, 8, 42⟩,
  ⟨538, 530, 6, 8, 44⟩,
  ⟨539, 1, 6, 6, 40⟩,
  ⟨539, 2, 8, 6, 38⟩,
  ⟨539, 8, 8, 6, 38⟩,
  ⟨539, 9, 6, 6, 60⟩,
  ⟨539, 10, 6, 8, 62⟩,
  ⟨539, 16, 6, 6, 40⟩,
  ⟨539, 17, 6, 8, 58⟩,
  ⟨539, 18, 6, 6, 60⟩,
  ⟨539, 512, 6, 8, 36⟩,
  ⟨539, 513, 6, 8, 54⟩,
  ⟨539, 514, 6, 8, 56⟩,
  ⟨539, 520, 6, 8, 56⟩,
  ⟨539, 521, 6, 8, 62⟩,
  ⟨539, 522, 6, 8, 64⟩,
  ⟨539, 528, 6, 8, 54⟩,
  ⟨539, 529, 4, 8, 60⟩,
  ⟨539, 530, 6, 8, 62⟩]

theorem erdos1011PriceS10A4L9Range534Keys : erdos1011PriceS10A4L9Range534Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range534Domain 534 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range534Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range534Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range534 {R J : Nat}
    (hR : 534 ≤ R ∧ R < 540) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range534Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range534Keys erdos1011PriceS10A4L9Range534Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range534
