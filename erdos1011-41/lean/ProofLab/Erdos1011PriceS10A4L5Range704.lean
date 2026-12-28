import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range704Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range704Table : List Erdos1011PriceWitness := [
  ⟨704, 64, 8, 8, 24⟩,
  ⟨704, 128, 8, 8, 24⟩,
  ⟨704, 192, 8, 8, 32⟩,
  ⟨704, 512, 8, 8, 24⟩,
  ⟨704, 576, 8, 8, 32⟩,
  ⟨704, 640, 8, 8, 32⟩,
  ⟨704, 704, 0, 8, 24⟩,
  ⟨705, 1, 8, 8, 32⟩,
  ⟨705, 64, 8, 8, 32⟩,
  ⟨705, 65, 8, 8, 48⟩,
  ⟨705, 128, 8, 8, 32⟩,
  ⟨705, 129, 8, 8, 48⟩,
  ⟨705, 192, 8, 8, 48⟩,
  ⟨705, 193, 8, 8, 48⟩,
  ⟨705, 512, 8, 8, 32⟩,
  ⟨705, 513, 8, 8, 48⟩,
  ⟨705, 576, 8, 8, 48⟩,
  ⟨705, 577, 8, 8, 48⟩,
  ⟨705, 640, 8, 8, 48⟩,
  ⟨705, 641, 8, 8, 48⟩,
  ⟨705, 704, 6, 8, 46⟩,
  ⟨705, 705, 0, 8, 32⟩,
  ⟨706, 2, 8, 8, 32⟩,
  ⟨706, 64, 8, 8, 32⟩,
  ⟨706, 66, 8, 8, 48⟩,
  ⟨706, 128, 8, 8, 32⟩,
  ⟨706, 130, 8, 8, 48⟩,
  ⟨706, 192, 8, 8, 48⟩,
  ⟨706, 194, 8, 8, 48⟩,
  ⟨706, 512, 8, 8, 32⟩,
  ⟨706, 514, 8, 8, 48⟩,
  ⟨706, 576, 8, 8, 48⟩,
  ⟨706, 578, 8, 8, 48⟩,
  ⟨706, 640, 8, 8, 48⟩,
  ⟨706, 642, 8, 8, 48⟩,
  ⟨706, 704, 6, 8, 46⟩,
  ⟨706, 706, 0, 8, 32⟩,
  ⟨707, 1, 8, 8, 40⟩,
  ⟨707, 2, 8, 8, 40⟩,
  ⟨707, 64, 8, 8, 40⟩,
  ⟨707, 65, 8, 8, 64⟩,
  ⟨707, 66, 8, 8, 64⟩,
  ⟨707, 128, 8, 8, 40⟩,
  ⟨707, 129, 8, 8, 64⟩,
  ⟨707, 130, 8, 8, 64⟩,
  ⟨707, 192, 8, 8, 64⟩,
  ⟨707, 193, 8, 8, 72⟩,
  ⟨707, 194, 8, 8, 72⟩,
  ⟨707, 512, 8, 8, 40⟩,
  ⟨707, 513, 8, 8, 64⟩,
  ⟨707, 514, 8, 8, 64⟩,
  ⟨707, 576, 8, 8, 64⟩,
  ⟨707, 577, 8, 8, 72⟩,
  ⟨707, 578, 8, 8, 72⟩,
  ⟨707, 640, 8, 8, 64⟩,
  ⟨707, 641, 8, 8, 72⟩,
  ⟨707, 642, 8, 8, 72⟩,
  ⟨707, 704, 6, 8, 68⟩,
  ⟨707, 705, 6, 8, 60⟩,
  ⟨707, 706, 6, 8, 60⟩,
  ⟨708, 4, 8, 8, 32⟩,
  ⟨708, 64, 8, 8, 32⟩,
  ⟨708, 68, 8, 8, 48⟩,
  ⟨708, 128, 8, 8, 32⟩,
  ⟨708, 132, 8, 8, 48⟩,
  ⟨708, 192, 8, 8, 48⟩,
  ⟨708, 196, 8, 8, 48⟩,
  ⟨708, 512, 8, 8, 32⟩,
  ⟨708, 516, 8, 8, 48⟩,
  ⟨708, 576, 8, 8, 48⟩,
  ⟨708, 580, 8, 8, 48⟩,
  ⟨708, 640, 8, 8, 48⟩,
  ⟨708, 644, 8, 8, 48⟩,
  ⟨708, 704, 6, 8, 46⟩,
  ⟨708, 708, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range704Keys : erdos1011PriceS10A4L5Range704Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range704Domain 704 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range704Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range704Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range704 {R J : Nat}
    (hR : 704 ≤ R ∧ R < 709) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range704Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range704Keys erdos1011PriceS10A4L5Range704Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range704
