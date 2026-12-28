import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range648Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range648Table : List Erdos1011PriceWitness := [
  ⟨648, 8, 8, 8, 24⟩,
  ⟨648, 128, 8, 8, 24⟩,
  ⟨648, 136, 8, 8, 32⟩,
  ⟨648, 512, 8, 8, 24⟩,
  ⟨648, 520, 8, 8, 32⟩,
  ⟨648, 640, 8, 8, 32⟩,
  ⟨648, 648, 0, 8, 24⟩,
  ⟨649, 1, 8, 8, 32⟩,
  ⟨649, 8, 8, 8, 32⟩,
  ⟨649, 9, 8, 8, 48⟩,
  ⟨649, 128, 8, 8, 32⟩,
  ⟨649, 129, 8, 8, 48⟩,
  ⟨649, 136, 8, 8, 48⟩,
  ⟨649, 137, 8, 8, 48⟩,
  ⟨649, 512, 8, 8, 32⟩,
  ⟨649, 513, 8, 8, 48⟩,
  ⟨649, 520, 8, 8, 48⟩,
  ⟨649, 521, 8, 8, 48⟩,
  ⟨649, 640, 8, 8, 48⟩,
  ⟨649, 641, 8, 8, 48⟩,
  ⟨649, 648, 8, 8, 48⟩,
  ⟨649, 649, 0, 8, 32⟩,
  ⟨650, 2, 8, 8, 32⟩,
  ⟨650, 8, 8, 8, 32⟩,
  ⟨650, 10, 8, 8, 48⟩,
  ⟨650, 128, 8, 8, 32⟩,
  ⟨650, 130, 8, 8, 48⟩,
  ⟨650, 136, 8, 8, 48⟩,
  ⟨650, 138, 8, 8, 48⟩,
  ⟨650, 512, 8, 8, 32⟩,
  ⟨650, 514, 8, 8, 48⟩,
  ⟨650, 520, 8, 8, 48⟩,
  ⟨650, 522, 8, 8, 48⟩,
  ⟨650, 640, 8, 8, 48⟩,
  ⟨650, 642, 8, 8, 48⟩,
  ⟨650, 648, 8, 8, 48⟩,
  ⟨650, 650, 0, 8, 32⟩,
  ⟨651, 1, 8, 8, 40⟩,
  ⟨651, 2, 8, 8, 40⟩,
  ⟨651, 8, 8, 6, 40⟩,
  ⟨651, 9, 8, 8, 64⟩,
  ⟨651, 10, 8, 8, 64⟩,
  ⟨651, 128, 8, 8, 40⟩,
  ⟨651, 129, 8, 8, 64⟩,
  ⟨651, 130, 8, 8, 64⟩,
  ⟨651, 136, 8, 8, 64⟩,
  ⟨651, 137, 8, 8, 72⟩,
  ⟨651, 138, 8, 8, 72⟩,
  ⟨651, 512, 8, 8, 40⟩,
  ⟨651, 513, 8, 8, 64⟩,
  ⟨651, 514, 8, 8, 64⟩,
  ⟨651, 520, 8, 8, 64⟩,
  ⟨651, 521, 8, 8, 72⟩,
  ⟨651, 522, 8, 8, 72⟩,
  ⟨651, 640, 8, 8, 64⟩,
  ⟨651, 641, 6, 8, 70⟩,
  ⟨651, 642, 6, 8, 70⟩,
  ⟨651, 648, 8, 8, 72⟩,
  ⟨651, 649, 6, 8, 64⟩,
  ⟨651, 650, 6, 8, 64⟩,
  ⟨652, 4, 8, 8, 32⟩,
  ⟨652, 8, 8, 8, 32⟩,
  ⟨652, 128, 8, 8, 32⟩,
  ⟨652, 132, 8, 8, 48⟩,
  ⟨652, 136, 8, 8, 48⟩,
  ⟨652, 512, 8, 8, 32⟩,
  ⟨652, 516, 8, 8, 48⟩,
  ⟨652, 520, 8, 8, 48⟩,
  ⟨652, 640, 8, 8, 48⟩,
  ⟨652, 644, 8, 8, 48⟩,
  ⟨652, 648, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range648Keys : erdos1011PriceS10A4L5Range648Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range648Domain 648 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range648Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range648Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range648 {R J : Nat}
    (hR : 648 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range648Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range648Keys erdos1011PriceS10A4L5Range648Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range648
