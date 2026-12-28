import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range704Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range704Table : List Erdos1011PriceWitness := [
  ⟨704, 64, 8, 8, 24⟩,
  ⟨704, 128, 8, 8, 24⟩,
  ⟨704, 512, 8, 8, 24⟩,
  ⟨704, 576, 8, 8, 32⟩,
  ⟨704, 640, 8, 8, 32⟩,
  ⟨705, 1, 8, 6, 30⟩,
  ⟨705, 64, 8, 8, 32⟩,
  ⟨705, 65, 8, 8, 48⟩,
  ⟨705, 128, 8, 6, 32⟩,
  ⟨705, 129, 8, 8, 48⟩,
  ⟨705, 512, 8, 8, 32⟩,
  ⟨705, 513, 6, 8, 48⟩,
  ⟨705, 576, 6, 8, 42⟩,
  ⟨705, 577, 6, 8, 44⟩,
  ⟨705, 640, 6, 8, 46⟩,
  ⟨705, 641, 6, 8, 48⟩,
  ⟨706, 2, 8, 6, 32⟩,
  ⟨706, 64, 8, 8, 32⟩,
  ⟨706, 66, 8, 8, 48⟩,
  ⟨706, 128, 8, 8, 32⟩,
  ⟨706, 130, 8, 8, 48⟩,
  ⟨706, 512, 8, 8, 32⟩,
  ⟨706, 514, 8, 8, 48⟩,
  ⟨706, 576, 6, 8, 48⟩,
  ⟨706, 578, 6, 8, 48⟩,
  ⟨706, 640, 6, 8, 46⟩,
  ⟨706, 642, 6, 8, 46⟩,
  ⟨707, 1, 8, 6, 38⟩,
  ⟨707, 2, 6, 6, 40⟩,
  ⟨707, 64, 6, 6, 40⟩,
  ⟨707, 65, 6, 6, 60⟩,
  ⟨707, 66, 6, 8, 58⟩,
  ⟨707, 128, 8, 6, 38⟩,
  ⟨707, 129, 6, 8, 62⟩,
  ⟨707, 130, 6, 6, 60⟩,
  ⟨707, 512, 6, 8, 36⟩,
  ⟨707, 513, 6, 8, 56⟩,
  ⟨707, 514, 6, 8, 54⟩,
  ⟨707, 576, 6, 8, 54⟩,
  ⟨707, 577, 6, 8, 62⟩,
  ⟨707, 578, 4, 8, 60⟩,
  ⟨707, 640, 6, 8, 56⟩,
  ⟨707, 641, 6, 8, 64⟩,
  ⟨707, 642, 6, 8, 62⟩,
  ⟨708, 4, 8, 6, 30⟩,
  ⟨708, 64, 8, 8, 32⟩,
  ⟨708, 68, 8, 8, 48⟩,
  ⟨708, 128, 8, 8, 32⟩,
  ⟨708, 132, 8, 8, 48⟩,
  ⟨708, 512, 8, 8, 32⟩,
  ⟨708, 516, 6, 8, 48⟩,
  ⟨708, 576, 6, 8, 44⟩,
  ⟨708, 580, 6, 8, 46⟩,
  ⟨708, 640, 6, 8, 44⟩,
  ⟨708, 644, 6, 8, 46⟩,
  ⟨709, 1, 8, 4, 38⟩,
  ⟨709, 4, 8, 6, 38⟩,
  ⟨709, 5, 8, 6, 60⟩,
  ⟨709, 64, 8, 8, 40⟩,
  ⟨709, 65, 6, 6, 64⟩,
  ⟨709, 68, 6, 8, 64⟩,
  ⟨709, 69, 6, 8, 72⟩,
  ⟨709, 128, 8, 6, 40⟩,
  ⟨709, 129, 8, 6, 64⟩,
  ⟨709, 132, 8, 6, 62⟩,
  ⟨709, 133, 8, 8, 72⟩,
  ⟨709, 512, 6, 8, 38⟩,
  ⟨709, 513, 6, 8, 58⟩,
  ⟨709, 516, 6, 8, 58⟩,
  ⟨709, 517, 6, 8, 66⟩,
  ⟨709, 576, 6, 8, 54⟩,
  ⟨709, 577, 6, 8, 62⟩,
  ⟨709, 580, 4, 8, 62⟩,
  ⟨709, 581, 6, 8, 58⟩,
  ⟨709, 640, 6, 8, 56⟩,
  ⟨709, 641, 6, 8, 64⟩,
  ⟨709, 644, 6, 8, 64⟩,
  ⟨709, 645, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L9Range704Keys : erdos1011PriceS10A4L9Range704Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range704Domain 704 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range704Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range704Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range704 {R J : Nat}
    (hR : 704 ≤ R ∧ R < 710) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range704Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range704Keys erdos1011PriceS10A4L9Range704Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range704
