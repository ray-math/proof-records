import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range649Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range649Table : List Erdos1011PriceWitness := [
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
  ⟨649, 640, 6, 8, 48⟩,
  ⟨649, 641, 6, 8, 46⟩,
  ⟨649, 648, 6, 8, 46⟩,
  ⟨649, 649, 0, 8, 32⟩,
  ⟨650, 2, 8, 6, 32⟩,
  ⟨650, 8, 8, 6, 32⟩,
  ⟨650, 10, 8, 8, 48⟩,
  ⟨650, 128, 8, 8, 32⟩,
  ⟨650, 130, 8, 8, 48⟩,
  ⟨650, 136, 8, 8, 48⟩,
  ⟨650, 138, 8, 8, 48⟩,
  ⟨650, 512, 8, 8, 32⟩,
  ⟨650, 514, 8, 8, 48⟩,
  ⟨650, 520, 8, 8, 48⟩,
  ⟨650, 522, 8, 8, 48⟩,
  ⟨650, 640, 6, 8, 44⟩,
  ⟨650, 642, 6, 8, 44⟩,
  ⟨650, 648, 6, 8, 44⟩,
  ⟨650, 650, 0, 8, 32⟩,
  ⟨651, 1, 8, 8, 40⟩,
  ⟨651, 2, 8, 6, 40⟩,
  ⟨651, 8, 8, 6, 38⟩,
  ⟨651, 9, 8, 8, 64⟩,
  ⟨651, 10, 8, 8, 64⟩,
  ⟨651, 128, 8, 8, 40⟩,
  ⟨651, 129, 6, 8, 64⟩,
  ⟨651, 130, 8, 8, 64⟩,
  ⟨651, 136, 8, 8, 64⟩,
  ⟨651, 137, 6, 8, 72⟩,
  ⟨651, 138, 8, 8, 72⟩,
  ⟨651, 512, 8, 8, 40⟩,
  ⟨651, 513, 6, 8, 64⟩,
  ⟨651, 514, 8, 8, 64⟩,
  ⟨651, 520, 8, 8, 64⟩,
  ⟨651, 521, 6, 8, 72⟩,
  ⟨651, 522, 8, 8, 72⟩,
  ⟨651, 640, 6, 8, 58⟩,
  ⟨651, 641, 6, 8, 62⟩,
  ⟨651, 642, 6, 8, 64⟩,
  ⟨651, 648, 6, 8, 66⟩,
  ⟨651, 649, 6, 8, 58⟩,
  ⟨651, 650, 6, 8, 60⟩,
  ⟨652, 4, 8, 8, 32⟩,
  ⟨652, 8, 8, 8, 32⟩,
  ⟨652, 128, 8, 8, 32⟩,
  ⟨652, 132, 8, 8, 48⟩,
  ⟨652, 136, 8, 8, 48⟩,
  ⟨652, 512, 8, 8, 32⟩,
  ⟨652, 516, 8, 8, 48⟩,
  ⟨652, 520, 8, 8, 48⟩,
  ⟨652, 640, 8, 8, 48⟩,
  ⟨652, 644, 6, 8, 48⟩,
  ⟨652, 648, 6, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range649Keys : erdos1011PriceS10A4L7Range649Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range649Domain 649 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range649Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range649Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range649 {R J : Nat}
    (hR : 649 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range649Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range649Keys erdos1011PriceS10A4L7Range649Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range649
