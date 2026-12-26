import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range535Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range535Table : List Erdos1011PriceWitness := [
  ⟨535, 1, 8, 8, 40⟩,
  ⟨535, 2, 8, 8, 40⟩,
  ⟨535, 4, 8, 8, 40⟩,
  ⟨535, 5, 8, 8, 64⟩,
  ⟨535, 16, 8, 8, 40⟩,
  ⟨535, 18, 8, 8, 64⟩,
  ⟨535, 20, 8, 8, 64⟩,
  ⟨535, 512, 8, 8, 40⟩,
  ⟨535, 513, 8, 8, 64⟩,
  ⟨535, 514, 8, 8, 64⟩,
  ⟨535, 516, 8, 8, 64⟩,
  ⟨535, 517, 8, 8, 72⟩,
  ⟨535, 528, 8, 8, 64⟩,
  ⟨535, 530, 8, 8, 72⟩,
  ⟨535, 532, 8, 8, 72⟩,
  ⟨536, 8, 8, 8, 24⟩,
  ⟨536, 16, 8, 8, 24⟩,
  ⟨536, 512, 8, 8, 24⟩,
  ⟨536, 520, 8, 8, 32⟩,
  ⟨536, 528, 8, 8, 32⟩,
  ⟨537, 1, 8, 8, 32⟩,
  ⟨537, 8, 8, 8, 32⟩,
  ⟨537, 9, 8, 8, 48⟩,
  ⟨537, 16, 8, 8, 32⟩,
  ⟨537, 512, 8, 8, 32⟩,
  ⟨537, 513, 8, 8, 48⟩,
  ⟨537, 520, 8, 8, 48⟩,
  ⟨537, 521, 8, 8, 48⟩,
  ⟨537, 528, 8, 8, 48⟩,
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
  ⟨539, 18, 8, 8, 64⟩,
  ⟨539, 512, 8, 8, 40⟩,
  ⟨539, 513, 8, 8, 64⟩,
  ⟨539, 514, 8, 8, 64⟩,
  ⟨539, 520, 8, 8, 64⟩,
  ⟨539, 521, 8, 8, 72⟩,
  ⟨539, 522, 8, 8, 72⟩,
  ⟨539, 528, 8, 8, 64⟩,
  ⟨539, 530, 8, 8, 72⟩,
  ⟨540, 4, 8, 8, 32⟩,
  ⟨540, 8, 8, 8, 32⟩,
  ⟨540, 16, 8, 8, 32⟩,
  ⟨540, 20, 8, 8, 48⟩,
  ⟨540, 512, 8, 8, 32⟩,
  ⟨540, 516, 8, 8, 48⟩,
  ⟨540, 520, 8, 8, 48⟩,
  ⟨540, 528, 8, 8, 48⟩,
  ⟨540, 532, 8, 8, 48⟩,
  ⟨541, 1, 8, 8, 40⟩,
  ⟨541, 4, 8, 8, 40⟩,
  ⟨541, 5, 8, 8, 64⟩,
  ⟨541, 8, 8, 8, 40⟩,
  ⟨541, 9, 8, 8, 64⟩,
  ⟨541, 16, 8, 8, 40⟩,
  ⟨541, 20, 8, 8, 64⟩,
  ⟨541, 512, 8, 8, 40⟩,
  ⟨541, 513, 8, 8, 64⟩,
  ⟨541, 516, 8, 8, 64⟩,
  ⟨541, 517, 8, 8, 72⟩,
  ⟨541, 520, 8, 8, 64⟩,
  ⟨541, 521, 8, 8, 72⟩,
  ⟨541, 528, 8, 8, 64⟩,
  ⟨541, 532, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range535Keys : erdos1011PriceS10A4L5Range535Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range535Domain 535 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range535Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range535Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range535 {R J : Nat}
    (hR : 535 ≤ R ∧ R < 542) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range535Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range535Keys erdos1011PriceS10A4L5Range535Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range535
