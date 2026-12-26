import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range623Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range623Table : List Erdos1011PriceWitness := [
  ⟨623, 1, 6, 4, 52⟩,
  ⟨623, 2, 6, 6, 52⟩,
  ⟨623, 4, 6, 6, 52⟩,
  ⟨623, 5, 6, 6, 84⟩,
  ⟨623, 8, 6, 4, 52⟩,
  ⟨623, 9, 6, 6, 84⟩,
  ⟨623, 10, 6, 6, 84⟩,
  ⟨623, 32, 6, 6, 52⟩,
  ⟨623, 33, 6, 6, 84⟩,
  ⟨623, 34, 6, 8, 82⟩,
  ⟨623, 36, 6, 8, 82⟩,
  ⟨623, 37, 6, 8, 102⟩,
  ⟨623, 40, 6, 6, 84⟩,
  ⟨623, 41, 6, 8, 104⟩,
  ⟨623, 42, 6, 8, 102⟩,
  ⟨623, 64, 6, 6, 52⟩,
  ⟨623, 65, 6, 6, 84⟩,
  ⟨623, 66, 6, 8, 82⟩,
  ⟨623, 68, 6, 8, 82⟩,
  ⟨623, 69, 6, 8, 102⟩,
  ⟨623, 72, 6, 6, 84⟩,
  ⟨623, 73, 6, 8, 104⟩,
  ⟨623, 74, 6, 8, 102⟩,
  ⟨623, 96, 6, 8, 82⟩,
  ⟨623, 97, 6, 8, 102⟩,
  ⟨623, 98, 4, 8, 96⟩,
  ⟨623, 100, 4, 8, 96⟩,
  ⟨623, 101, 4, 8, 102⟩,
  ⟨623, 104, 6, 8, 102⟩,
  ⟨623, 105, 4, 8, 110⟩,
  ⟨623, 106, 4, 8, 102⟩,
  ⟨623, 512, 6, 6, 52⟩,
  ⟨623, 513, 6, 6, 84⟩,
  ⟨623, 514, 6, 8, 82⟩,
  ⟨623, 516, 6, 8, 82⟩,
  ⟨623, 517, 6, 8, 102⟩,
  ⟨623, 520, 6, 6, 84⟩,
  ⟨623, 521, 6, 8, 104⟩,
  ⟨623, 522, 6, 8, 102⟩,
  ⟨623, 544, 6, 8, 82⟩,
  ⟨623, 545, 6, 8, 102⟩,
  ⟨623, 546, 4, 8, 96⟩,
  ⟨623, 548, 4, 8, 96⟩,
  ⟨623, 549, 4, 8, 102⟩,
  ⟨623, 552, 6, 8, 102⟩,
  ⟨623, 553, 4, 8, 110⟩,
  ⟨623, 554, 4, 8, 102⟩,
  ⟨623, 576, 6, 8, 82⟩,
  ⟨623, 577, 6, 8, 102⟩,
  ⟨623, 578, 4, 8, 96⟩,
  ⟨623, 580, 4, 8, 96⟩,
  ⟨623, 581, 4, 8, 102⟩,
  ⟨623, 584, 6, 8, 102⟩,
  ⟨623, 585, 4, 8, 110⟩,
  ⟨623, 586, 4, 8, 102⟩,
  ⟨623, 608, 4, 8, 96⟩,
  ⟨623, 609, 4, 8, 102⟩,
  ⟨623, 610, 4, 8, 94⟩,
  ⟨623, 612, 4, 8, 94⟩,
  ⟨623, 616, 4, 8, 102⟩,
  ⟨624, 16, 8, 8, 32⟩,
  ⟨624, 32, 8, 8, 32⟩,
  ⟨624, 48, 8, 8, 48⟩,
  ⟨624, 64, 8, 8, 32⟩,
  ⟨624, 80, 8, 8, 48⟩,
  ⟨624, 96, 8, 8, 48⟩,
  ⟨624, 112, 8, 8, 48⟩,
  ⟨624, 512, 8, 8, 32⟩,
  ⟨624, 528, 8, 8, 48⟩,
  ⟨624, 544, 8, 8, 48⟩,
  ⟨624, 560, 8, 8, 48⟩,
  ⟨624, 576, 8, 8, 48⟩,
  ⟨624, 592, 8, 8, 48⟩,
  ⟨624, 608, 6, 8, 46⟩,
  ⟨624, 624, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range623Keys : erdos1011PriceS10A4L5Range623Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range623Domain 623 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range623Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range623Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range623 {R J : Nat}
    (hR : 623 ≤ R ∧ R < 625) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range623Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range623Keys erdos1011PriceS10A4L5Range623Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range623
