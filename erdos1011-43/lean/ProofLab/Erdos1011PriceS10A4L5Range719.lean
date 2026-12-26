import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range719Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range719Table : List Erdos1011PriceWitness := [
  ⟨719, 1, 6, 4, 52⟩,
  ⟨719, 2, 6, 6, 52⟩,
  ⟨719, 4, 6, 6, 52⟩,
  ⟨719, 5, 6, 6, 84⟩,
  ⟨719, 8, 6, 4, 52⟩,
  ⟨719, 9, 6, 6, 84⟩,
  ⟨719, 10, 6, 6, 84⟩,
  ⟨719, 64, 6, 6, 52⟩,
  ⟨719, 65, 6, 6, 84⟩,
  ⟨719, 66, 6, 8, 82⟩,
  ⟨719, 68, 6, 8, 82⟩,
  ⟨719, 69, 6, 8, 102⟩,
  ⟨719, 72, 6, 6, 84⟩,
  ⟨719, 73, 6, 8, 104⟩,
  ⟨719, 74, 6, 8, 102⟩,
  ⟨719, 128, 6, 6, 52⟩,
  ⟨719, 129, 6, 6, 84⟩,
  ⟨719, 130, 6, 8, 82⟩,
  ⟨719, 132, 6, 8, 82⟩,
  ⟨719, 133, 6, 8, 102⟩,
  ⟨719, 136, 6, 6, 84⟩,
  ⟨719, 137, 6, 8, 104⟩,
  ⟨719, 138, 6, 8, 102⟩,
  ⟨719, 192, 6, 8, 82⟩,
  ⟨719, 193, 6, 8, 102⟩,
  ⟨719, 194, 4, 8, 96⟩,
  ⟨719, 196, 4, 8, 96⟩,
  ⟨719, 197, 4, 8, 102⟩,
  ⟨719, 200, 6, 8, 102⟩,
  ⟨719, 201, 4, 8, 110⟩,
  ⟨719, 202, 4, 8, 102⟩,
  ⟨719, 512, 6, 6, 52⟩,
  ⟨719, 513, 6, 6, 84⟩,
  ⟨719, 514, 6, 8, 82⟩,
  ⟨719, 516, 6, 8, 82⟩,
  ⟨719, 517, 6, 8, 102⟩,
  ⟨719, 520, 6, 6, 84⟩,
  ⟨719, 521, 6, 8, 104⟩,
  ⟨719, 522, 6, 8, 102⟩,
  ⟨719, 576, 6, 8, 82⟩,
  ⟨719, 577, 6, 8, 102⟩,
  ⟨719, 578, 4, 8, 96⟩,
  ⟨719, 580, 4, 8, 96⟩,
  ⟨719, 581, 4, 8, 102⟩,
  ⟨719, 584, 6, 8, 102⟩,
  ⟨719, 585, 4, 8, 110⟩,
  ⟨719, 586, 4, 8, 102⟩,
  ⟨719, 640, 6, 8, 82⟩,
  ⟨719, 641, 6, 8, 102⟩,
  ⟨719, 642, 4, 8, 96⟩,
  ⟨719, 644, 4, 8, 96⟩,
  ⟨719, 645, 4, 8, 102⟩,
  ⟨719, 648, 6, 8, 102⟩,
  ⟨719, 649, 4, 8, 110⟩,
  ⟨719, 650, 4, 8, 102⟩,
  ⟨719, 704, 4, 8, 96⟩,
  ⟨719, 705, 4, 8, 102⟩,
  ⟨719, 706, 4, 8, 94⟩,
  ⟨719, 708, 4, 8, 94⟩,
  ⟨719, 712, 4, 8, 102⟩,
  ⟨720, 16, 8, 8, 32⟩,
  ⟨720, 64, 8, 8, 32⟩,
  ⟨720, 80, 8, 8, 48⟩,
  ⟨720, 128, 8, 8, 32⟩,
  ⟨720, 144, 8, 8, 48⟩,
  ⟨720, 192, 8, 8, 48⟩,
  ⟨720, 208, 8, 8, 48⟩,
  ⟨720, 512, 8, 8, 32⟩,
  ⟨720, 528, 8, 8, 48⟩,
  ⟨720, 576, 8, 8, 48⟩,
  ⟨720, 592, 8, 8, 48⟩,
  ⟨720, 640, 8, 8, 48⟩,
  ⟨720, 656, 8, 8, 48⟩,
  ⟨720, 704, 6, 8, 46⟩,
  ⟨720, 720, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range719Keys : erdos1011PriceS10A4L5Range719Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range719Domain 719 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range719Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range719Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range719 {R J : Nat}
    (hR : 719 ≤ R ∧ R < 721) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range719Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range719Keys erdos1011PriceS10A4L5Range719Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range719
