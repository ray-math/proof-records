import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range534Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range534Table : List Erdos1011PriceWitness := [
  ⟨534, 2, 8, 8, 32⟩,
  ⟨534, 4, 8, 8, 32⟩,
  ⟨534, 16, 8, 8, 32⟩,
  ⟨534, 18, 8, 8, 48⟩,
  ⟨534, 20, 8, 8, 48⟩,
  ⟨534, 512, 8, 8, 32⟩,
  ⟨534, 514, 8, 8, 48⟩,
  ⟨534, 516, 8, 8, 48⟩,
  ⟨534, 528, 8, 8, 48⟩,
  ⟨534, 530, 8, 8, 48⟩,
  ⟨534, 532, 8, 8, 48⟩,
  ⟨535, 1, 8, 8, 40⟩,
  ⟨535, 2, 8, 8, 40⟩,
  ⟨535, 4, 8, 8, 40⟩,
  ⟨535, 5, 8, 8, 64⟩,
  ⟨535, 16, 8, 6, 40⟩,
  ⟨535, 17, 8, 8, 64⟩,
  ⟨535, 18, 8, 8, 64⟩,
  ⟨535, 20, 8, 8, 64⟩,
  ⟨535, 21, 8, 8, 72⟩,
  ⟨535, 512, 8, 8, 40⟩,
  ⟨535, 513, 8, 8, 64⟩,
  ⟨535, 514, 8, 8, 64⟩,
  ⟨535, 516, 8, 8, 64⟩,
  ⟨535, 517, 8, 8, 72⟩,
  ⟨535, 528, 8, 8, 64⟩,
  ⟨535, 529, 8, 8, 72⟩,
  ⟨535, 530, 6, 8, 72⟩,
  ⟨535, 532, 8, 8, 72⟩,
  ⟨535, 533, 8, 8, 64⟩,
  ⟨536, 8, 8, 8, 24⟩,
  ⟨536, 16, 8, 8, 24⟩,
  ⟨536, 512, 8, 8, 24⟩,
  ⟨536, 520, 8, 8, 32⟩,
  ⟨536, 528, 8, 8, 32⟩,
  ⟨537, 1, 8, 8, 32⟩,
  ⟨537, 8, 8, 8, 32⟩,
  ⟨537, 9, 8, 8, 48⟩,
  ⟨537, 16, 8, 8, 32⟩,
  ⟨537, 17, 8, 8, 48⟩,
  ⟨537, 512, 8, 8, 32⟩,
  ⟨537, 513, 8, 8, 48⟩,
  ⟨537, 520, 8, 8, 48⟩,
  ⟨537, 521, 8, 8, 48⟩,
  ⟨537, 528, 8, 8, 48⟩,
  ⟨537, 529, 8, 8, 48⟩,
  ⟨538, 2, 8, 8, 32⟩,
  ⟨538, 8, 8, 8, 32⟩,
  ⟨538, 10, 8, 8, 48⟩,
  ⟨538, 16, 8, 8, 32⟩,
  ⟨538, 18, 8, 8, 48⟩,
  ⟨538, 512, 8, 8, 32⟩,
  ⟨538, 514, 8, 8, 48⟩,
  ⟨538, 520, 8, 8, 48⟩,
  ⟨538, 522, 8, 8, 48⟩,
  ⟨538, 528, 8, 8, 48⟩,
  ⟨538, 530, 8, 8, 48⟩,
  ⟨539, 1, 8, 8, 40⟩,
  ⟨539, 2, 8, 8, 40⟩,
  ⟨539, 8, 8, 8, 40⟩,
  ⟨539, 9, 8, 8, 64⟩,
  ⟨539, 10, 8, 8, 64⟩,
  ⟨539, 16, 8, 8, 40⟩,
  ⟨539, 17, 8, 8, 64⟩,
  ⟨539, 18, 8, 8, 64⟩,
  ⟨539, 512, 8, 8, 40⟩,
  ⟨539, 513, 8, 8, 64⟩,
  ⟨539, 514, 8, 8, 64⟩,
  ⟨539, 520, 8, 8, 64⟩,
  ⟨539, 521, 6, 8, 72⟩,
  ⟨539, 522, 8, 8, 72⟩,
  ⟨539, 528, 8, 8, 64⟩,
  ⟨539, 529, 6, 8, 68⟩,
  ⟨539, 530, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range534Keys : erdos1011PriceS10A4L7Range534Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range534Domain 534 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range534Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range534Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range534 {R J : Nat}
    (hR : 534 ≤ R ∧ R < 540) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range534Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range534Keys erdos1011PriceS10A4L7Range534Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range534
