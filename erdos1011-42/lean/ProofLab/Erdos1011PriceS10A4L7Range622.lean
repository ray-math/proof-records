import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range622Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range622Table : List Erdos1011PriceWitness := [
  ⟨622, 2, 8, 6, 48⟩,
  ⟨622, 4, 8, 8, 48⟩,
  ⟨622, 8, 8, 6, 48⟩,
  ⟨622, 10, 8, 8, 80⟩,
  ⟨622, 32, 8, 6, 48⟩,
  ⟨622, 34, 8, 8, 80⟩,
  ⟨622, 36, 6, 8, 78⟩,
  ⟨622, 40, 8, 8, 80⟩,
  ⟨622, 42, 6, 8, 96⟩,
  ⟨622, 64, 8, 6, 48⟩,
  ⟨622, 66, 8, 8, 80⟩,
  ⟨622, 68, 6, 8, 78⟩,
  ⟨622, 72, 8, 8, 80⟩,
  ⟨622, 74, 6, 8, 96⟩,
  ⟨622, 512, 8, 8, 48⟩,
  ⟨622, 514, 6, 8, 78⟩,
  ⟨622, 516, 6, 8, 72⟩,
  ⟨622, 520, 6, 8, 78⟩,
  ⟨622, 522, 6, 8, 90⟩,
  ⟨622, 544, 6, 8, 78⟩,
  ⟨622, 546, 6, 8, 90⟩,
  ⟨622, 548, 6, 8, 84⟩,
  ⟨622, 552, 6, 8, 90⟩,
  ⟨622, 554, 6, 8, 90⟩,
  ⟨622, 576, 6, 8, 78⟩,
  ⟨622, 578, 6, 8, 90⟩,
  ⟨622, 580, 6, 8, 84⟩,
  ⟨622, 584, 6, 8, 90⟩,
  ⟨622, 586, 6, 8, 90⟩,
  ⟨623, 1, 6, 6, 52⟩,
  ⟨623, 2, 6, 6, 52⟩,
  ⟨623, 4, 6, 6, 52⟩,
  ⟨623, 5, 6, 8, 82⟩,
  ⟨623, 8, 6, 4, 52⟩,
  ⟨623, 9, 6, 6, 84⟩,
  ⟨623, 10, 6, 6, 84⟩,
  ⟨623, 32, 6, 4, 52⟩,
  ⟨623, 33, 6, 6, 84⟩,
  ⟨623, 34, 6, 6, 84⟩,
  ⟨623, 36, 6, 6, 84⟩,
  ⟨623, 37, 6, 8, 102⟩,
  ⟨623, 40, 6, 6, 84⟩,
  ⟨623, 41, 6, 8, 104⟩,
  ⟨623, 42, 6, 8, 104⟩,
  ⟨623, 64, 6, 6, 52⟩,
  ⟨623, 66, 6, 8, 82⟩,
  ⟨623, 68, 6, 8, 82⟩,
  ⟨623, 72, 6, 6, 84⟩,
  ⟨623, 74, 6, 8, 102⟩,
  ⟨623, 512, 6, 6, 52⟩,
  ⟨623, 513, 6, 8, 82⟩,
  ⟨623, 514, 6, 8, 82⟩,
  ⟨623, 516, 6, 8, 82⟩,
  ⟨623, 517, 4, 8, 96⟩,
  ⟨623, 520, 6, 6, 84⟩,
  ⟨623, 521, 6, 8, 102⟩,
  ⟨623, 522, 6, 8, 102⟩,
  ⟨623, 544, 6, 6, 84⟩,
  ⟨623, 545, 6, 8, 102⟩,
  ⟨623, 546, 6, 8, 102⟩,
  ⟨623, 548, 6, 8, 102⟩,
  ⟨623, 549, 4, 8, 102⟩,
  ⟨623, 552, 6, 8, 104⟩,
  ⟨623, 553, 4, 8, 110⟩,
  ⟨623, 554, 4, 8, 110⟩,
  ⟨623, 576, 6, 8, 82⟩,
  ⟨623, 578, 4, 8, 96⟩,
  ⟨623, 580, 4, 8, 96⟩,
  ⟨623, 584, 6, 8, 102⟩,
  ⟨623, 586, 4, 8, 102⟩,
  ⟨624, 16, 8, 8, 32⟩,
  ⟨624, 32, 8, 8, 32⟩,
  ⟨624, 64, 8, 8, 32⟩,
  ⟨624, 80, 8, 8, 48⟩,
  ⟨624, 512, 8, 8, 32⟩,
  ⟨624, 528, 8, 8, 48⟩,
  ⟨624, 544, 8, 8, 48⟩,
  ⟨624, 576, 8, 8, 48⟩,
  ⟨624, 592, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range622Keys : erdos1011PriceS10A4L7Range622Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range622Domain 622 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range622Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range622Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range622 {R J : Nat}
    (hR : 622 ≤ R ∧ R < 625) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range622Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range622Keys erdos1011PriceS10A4L7Range622Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range622
