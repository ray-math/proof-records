import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range607Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range607Table : List Erdos1011PriceWitness := [
  ⟨607, 1, 6, 6, 56⟩,
  ⟨607, 2, 6, 6, 56⟩,
  ⟨607, 4, 6, 6, 56⟩,
  ⟨607, 5, 6, 8, 86⟩,
  ⟨607, 8, 6, 6, 56⟩,
  ⟨607, 9, 6, 8, 86⟩,
  ⟨607, 10, 6, 8, 86⟩,
  ⟨607, 16, 6, 6, 56⟩,
  ⟨607, 18, 6, 8, 86⟩,
  ⟨607, 20, 6, 8, 86⟩,
  ⟨607, 64, 6, 6, 56⟩,
  ⟨607, 65, 6, 8, 86⟩,
  ⟨607, 66, 6, 8, 86⟩,
  ⟨607, 68, 6, 8, 86⟩,
  ⟨607, 69, 6, 8, 104⟩,
  ⟨607, 72, 6, 8, 86⟩,
  ⟨607, 73, 6, 8, 104⟩,
  ⟨607, 74, 6, 8, 104⟩,
  ⟨607, 80, 6, 8, 86⟩,
  ⟨607, 82, 6, 8, 104⟩,
  ⟨607, 84, 6, 8, 104⟩,
  ⟨607, 512, 6, 6, 56⟩,
  ⟨607, 513, 6, 8, 86⟩,
  ⟨607, 514, 6, 8, 86⟩,
  ⟨607, 516, 6, 8, 86⟩,
  ⟨607, 517, 6, 8, 104⟩,
  ⟨607, 520, 6, 8, 86⟩,
  ⟨607, 521, 6, 8, 104⟩,
  ⟨607, 522, 6, 8, 104⟩,
  ⟨607, 528, 6, 8, 86⟩,
  ⟨607, 530, 6, 8, 104⟩,
  ⟨607, 532, 6, 8, 104⟩,
  ⟨607, 576, 6, 8, 86⟩,
  ⟨607, 577, 6, 8, 104⟩,
  ⟨607, 578, 6, 8, 104⟩,
  ⟨607, 580, 6, 8, 104⟩,
  ⟨607, 581, 4, 8, 110⟩,
  ⟨607, 584, 6, 8, 104⟩,
  ⟨607, 585, 4, 8, 110⟩,
  ⟨607, 586, 4, 8, 110⟩,
  ⟨607, 592, 6, 8, 104⟩,
  ⟨607, 594, 4, 8, 110⟩,
  ⟨607, 596, 4, 8, 110⟩,
  ⟨608, 32, 8, 8, 24⟩,
  ⟨608, 64, 8, 8, 24⟩,
  ⟨608, 96, 8, 8, 32⟩,
  ⟨608, 512, 8, 8, 24⟩,
  ⟨608, 544, 8, 8, 32⟩,
  ⟨608, 576, 8, 8, 32⟩,
  ⟨608, 608, 0, 8, 24⟩,
  ⟨609, 1, 8, 8, 32⟩,
  ⟨609, 32, 8, 8, 32⟩,
  ⟨609, 33, 8, 8, 48⟩,
  ⟨609, 64, 8, 8, 32⟩,
  ⟨609, 65, 8, 8, 48⟩,
  ⟨609, 96, 8, 8, 48⟩,
  ⟨609, 97, 8, 8, 48⟩,
  ⟨609, 512, 8, 8, 32⟩,
  ⟨609, 513, 8, 8, 48⟩,
  ⟨609, 544, 8, 8, 48⟩,
  ⟨609, 545, 8, 8, 48⟩,
  ⟨609, 576, 8, 8, 48⟩,
  ⟨609, 577, 8, 8, 48⟩,
  ⟨609, 608, 6, 8, 46⟩,
  ⟨609, 609, 0, 8, 32⟩,
  ⟨610, 2, 8, 8, 32⟩,
  ⟨610, 32, 8, 8, 32⟩,
  ⟨610, 34, 8, 8, 48⟩,
  ⟨610, 64, 8, 8, 32⟩,
  ⟨610, 66, 8, 8, 48⟩,
  ⟨610, 96, 8, 8, 48⟩,
  ⟨610, 98, 8, 8, 48⟩,
  ⟨610, 512, 8, 8, 32⟩,
  ⟨610, 514, 8, 8, 48⟩,
  ⟨610, 544, 8, 8, 48⟩,
  ⟨610, 546, 8, 8, 48⟩,
  ⟨610, 576, 8, 8, 48⟩,
  ⟨610, 578, 8, 8, 48⟩,
  ⟨610, 608, 6, 8, 46⟩,
  ⟨610, 610, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range607Keys : erdos1011PriceS10A4L5Range607Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range607Domain 607 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range607Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range607Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range607 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 611) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range607Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range607Keys erdos1011PriceS10A4L5Range607Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range607
