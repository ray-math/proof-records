import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range526Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 8, 8, 32⟩,
  ⟨526, 4, 8, 8, 32⟩,
  ⟨526, 8, 8, 8, 32⟩,
  ⟨526, 10, 8, 8, 48⟩,
  ⟨526, 512, 8, 8, 32⟩,
  ⟨526, 514, 8, 8, 48⟩,
  ⟨526, 516, 8, 8, 48⟩,
  ⟨526, 520, 8, 8, 48⟩,
  ⟨526, 522, 8, 8, 48⟩,
  ⟨527, 1, 8, 8, 40⟩,
  ⟨527, 2, 8, 8, 40⟩,
  ⟨527, 4, 8, 8, 40⟩,
  ⟨527, 5, 8, 8, 64⟩,
  ⟨527, 8, 8, 8, 40⟩,
  ⟨527, 9, 8, 8, 64⟩,
  ⟨527, 10, 8, 8, 64⟩,
  ⟨527, 512, 8, 8, 40⟩,
  ⟨527, 513, 8, 8, 64⟩,
  ⟨527, 514, 8, 8, 64⟩,
  ⟨527, 516, 8, 8, 64⟩,
  ⟨527, 517, 8, 8, 72⟩,
  ⟨527, 520, 8, 8, 64⟩,
  ⟨527, 521, 8, 8, 72⟩,
  ⟨527, 522, 8, 8, 72⟩,
  ⟨528, 16, 8, 8, 16⟩,
  ⟨528, 512, 8, 8, 16⟩,
  ⟨528, 528, 0, 8, 16⟩,
  ⟨529, 1, 8, 8, 24⟩,
  ⟨529, 16, 8, 8, 24⟩,
  ⟨529, 512, 8, 8, 24⟩,
  ⟨529, 513, 8, 8, 32⟩,
  ⟨529, 528, 8, 8, 32⟩,
  ⟨530, 2, 8, 8, 24⟩,
  ⟨530, 16, 8, 8, 24⟩,
  ⟨530, 18, 8, 8, 32⟩,
  ⟨530, 512, 8, 8, 24⟩,
  ⟨530, 514, 8, 8, 32⟩,
  ⟨530, 528, 8, 8, 32⟩,
  ⟨530, 530, 0, 8, 24⟩,
  ⟨531, 1, 8, 8, 32⟩,
  ⟨531, 2, 8, 8, 32⟩,
  ⟨531, 16, 8, 8, 32⟩,
  ⟨531, 18, 8, 8, 48⟩,
  ⟨531, 512, 8, 8, 32⟩,
  ⟨531, 513, 8, 8, 48⟩,
  ⟨531, 514, 8, 8, 48⟩,
  ⟨531, 528, 8, 8, 48⟩,
  ⟨531, 530, 8, 8, 48⟩,
  ⟨532, 4, 8, 8, 24⟩,
  ⟨532, 16, 8, 8, 24⟩,
  ⟨532, 20, 8, 8, 32⟩,
  ⟨532, 512, 8, 8, 24⟩,
  ⟨532, 516, 8, 8, 32⟩,
  ⟨532, 528, 8, 8, 32⟩,
  ⟨532, 532, 0, 8, 24⟩,
  ⟨533, 1, 8, 8, 32⟩,
  ⟨533, 4, 8, 8, 32⟩,
  ⟨533, 5, 8, 8, 48⟩,
  ⟨533, 16, 8, 8, 32⟩,
  ⟨533, 20, 8, 8, 48⟩,
  ⟨533, 512, 8, 8, 32⟩,
  ⟨533, 513, 8, 8, 48⟩,
  ⟨533, 516, 8, 8, 48⟩,
  ⟨533, 517, 8, 8, 48⟩,
  ⟨533, 528, 8, 8, 48⟩,
  ⟨533, 532, 8, 8, 48⟩,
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
  ⟨534, 532, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range526Keys : erdos1011PriceS10A4L5Range526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range526Domain 526 9 := by decide +kernel

theorem erdos1011PriceS10A4L5Range526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 535) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range526Keys erdos1011PriceS10A4L5Range526Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range526
