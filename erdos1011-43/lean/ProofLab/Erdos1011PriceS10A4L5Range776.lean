import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range776Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range776Table : List Erdos1011PriceWitness := [
  ⟨776, 8, 8, 8, 24⟩,
  ⟨776, 256, 8, 8, 24⟩,
  ⟨776, 264, 8, 8, 32⟩,
  ⟨776, 512, 8, 8, 24⟩,
  ⟨776, 520, 8, 8, 32⟩,
  ⟨776, 768, 8, 8, 32⟩,
  ⟨776, 776, 0, 8, 24⟩,
  ⟨777, 1, 8, 8, 32⟩,
  ⟨777, 8, 8, 8, 32⟩,
  ⟨777, 9, 8, 8, 48⟩,
  ⟨777, 256, 8, 8, 32⟩,
  ⟨777, 257, 8, 8, 48⟩,
  ⟨777, 264, 8, 8, 48⟩,
  ⟨777, 265, 8, 8, 48⟩,
  ⟨777, 512, 8, 8, 32⟩,
  ⟨777, 513, 8, 8, 48⟩,
  ⟨777, 520, 8, 8, 48⟩,
  ⟨777, 521, 8, 8, 48⟩,
  ⟨777, 768, 8, 8, 48⟩,
  ⟨777, 769, 8, 8, 48⟩,
  ⟨777, 776, 8, 8, 48⟩,
  ⟨777, 777, 0, 8, 32⟩,
  ⟨778, 2, 8, 8, 32⟩,
  ⟨778, 8, 8, 8, 32⟩,
  ⟨778, 10, 8, 8, 48⟩,
  ⟨778, 256, 8, 8, 32⟩,
  ⟨778, 258, 8, 8, 48⟩,
  ⟨778, 264, 8, 8, 48⟩,
  ⟨778, 266, 8, 8, 48⟩,
  ⟨778, 512, 8, 8, 32⟩,
  ⟨778, 514, 8, 8, 48⟩,
  ⟨778, 520, 8, 8, 48⟩,
  ⟨778, 522, 8, 8, 48⟩,
  ⟨778, 768, 8, 8, 48⟩,
  ⟨778, 770, 8, 8, 48⟩,
  ⟨778, 776, 8, 8, 48⟩,
  ⟨778, 778, 0, 8, 32⟩,
  ⟨779, 1, 8, 8, 40⟩,
  ⟨779, 2, 8, 8, 40⟩,
  ⟨779, 8, 8, 6, 40⟩,
  ⟨779, 9, 8, 8, 64⟩,
  ⟨779, 10, 8, 8, 64⟩,
  ⟨779, 256, 8, 8, 40⟩,
  ⟨779, 257, 8, 8, 64⟩,
  ⟨779, 258, 8, 8, 64⟩,
  ⟨779, 264, 8, 8, 64⟩,
  ⟨779, 265, 8, 8, 72⟩,
  ⟨779, 266, 8, 8, 72⟩,
  ⟨779, 512, 8, 8, 40⟩,
  ⟨779, 513, 8, 8, 64⟩,
  ⟨779, 514, 8, 8, 64⟩,
  ⟨779, 520, 8, 8, 64⟩,
  ⟨779, 521, 8, 8, 72⟩,
  ⟨779, 522, 8, 8, 72⟩,
  ⟨779, 768, 8, 8, 64⟩,
  ⟨779, 769, 6, 8, 70⟩,
  ⟨779, 770, 6, 8, 70⟩,
  ⟨779, 776, 8, 8, 72⟩,
  ⟨779, 777, 6, 8, 64⟩,
  ⟨779, 778, 6, 8, 64⟩,
  ⟨780, 4, 8, 8, 32⟩,
  ⟨780, 8, 8, 8, 32⟩,
  ⟨780, 256, 8, 8, 32⟩,
  ⟨780, 260, 8, 8, 48⟩,
  ⟨780, 264, 8, 8, 48⟩,
  ⟨780, 512, 8, 8, 32⟩,
  ⟨780, 516, 8, 8, 48⟩,
  ⟨780, 520, 8, 8, 48⟩,
  ⟨780, 768, 8, 8, 48⟩,
  ⟨780, 772, 8, 8, 48⟩,
  ⟨780, 776, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range776Keys : erdos1011PriceS10A4L5Range776Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range776Domain 776 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range776Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range776Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range776 {R J : Nat}
    (hR : 776 ≤ R ∧ R < 781) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range776Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range776Keys erdos1011PriceS10A4L5Range776Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range776
