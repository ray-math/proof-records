import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range847Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range847Table : List Erdos1011PriceWitness := [
  ⟨847, 1, 6, 4, 52⟩,
  ⟨847, 2, 6, 6, 52⟩,
  ⟨847, 4, 6, 6, 52⟩,
  ⟨847, 5, 6, 6, 84⟩,
  ⟨847, 8, 6, 4, 52⟩,
  ⟨847, 9, 6, 6, 84⟩,
  ⟨847, 10, 6, 6, 84⟩,
  ⟨847, 64, 6, 6, 52⟩,
  ⟨847, 65, 6, 6, 84⟩,
  ⟨847, 66, 6, 8, 82⟩,
  ⟨847, 68, 6, 8, 82⟩,
  ⟨847, 69, 6, 8, 102⟩,
  ⟨847, 72, 6, 6, 84⟩,
  ⟨847, 73, 6, 8, 104⟩,
  ⟨847, 74, 6, 8, 102⟩,
  ⟨847, 256, 6, 6, 52⟩,
  ⟨847, 257, 6, 6, 84⟩,
  ⟨847, 258, 6, 8, 82⟩,
  ⟨847, 260, 6, 8, 82⟩,
  ⟨847, 261, 6, 8, 102⟩,
  ⟨847, 264, 6, 6, 84⟩,
  ⟨847, 265, 6, 8, 104⟩,
  ⟨847, 266, 6, 8, 102⟩,
  ⟨847, 320, 6, 8, 82⟩,
  ⟨847, 321, 6, 8, 102⟩,
  ⟨847, 322, 4, 8, 96⟩,
  ⟨847, 324, 4, 8, 96⟩,
  ⟨847, 325, 4, 8, 102⟩,
  ⟨847, 328, 6, 8, 102⟩,
  ⟨847, 329, 4, 8, 110⟩,
  ⟨847, 330, 4, 8, 102⟩,
  ⟨847, 512, 6, 6, 52⟩,
  ⟨847, 513, 6, 6, 84⟩,
  ⟨847, 514, 6, 8, 82⟩,
  ⟨847, 516, 6, 8, 82⟩,
  ⟨847, 517, 6, 8, 102⟩,
  ⟨847, 520, 6, 6, 84⟩,
  ⟨847, 521, 6, 8, 104⟩,
  ⟨847, 522, 6, 8, 102⟩,
  ⟨847, 576, 6, 8, 82⟩,
  ⟨847, 577, 6, 8, 102⟩,
  ⟨847, 578, 4, 8, 96⟩,
  ⟨847, 580, 4, 8, 96⟩,
  ⟨847, 581, 4, 8, 102⟩,
  ⟨847, 584, 6, 8, 102⟩,
  ⟨847, 585, 4, 8, 110⟩,
  ⟨847, 586, 4, 8, 102⟩,
  ⟨847, 768, 6, 8, 82⟩,
  ⟨847, 769, 6, 8, 102⟩,
  ⟨847, 770, 4, 8, 96⟩,
  ⟨847, 772, 4, 8, 96⟩,
  ⟨847, 773, 4, 8, 102⟩,
  ⟨847, 776, 6, 8, 102⟩,
  ⟨847, 777, 4, 8, 110⟩,
  ⟨847, 778, 4, 8, 102⟩,
  ⟨847, 832, 4, 8, 96⟩,
  ⟨847, 833, 4, 8, 102⟩,
  ⟨847, 834, 4, 8, 94⟩,
  ⟨847, 836, 4, 8, 94⟩,
  ⟨847, 840, 4, 8, 102⟩,
  ⟨848, 16, 8, 8, 32⟩,
  ⟨848, 64, 8, 8, 32⟩,
  ⟨848, 80, 8, 8, 48⟩,
  ⟨848, 256, 8, 8, 32⟩,
  ⟨848, 272, 8, 8, 48⟩,
  ⟨848, 320, 8, 8, 48⟩,
  ⟨848, 336, 8, 8, 48⟩,
  ⟨848, 512, 8, 8, 32⟩,
  ⟨848, 528, 8, 8, 48⟩,
  ⟨848, 576, 8, 8, 48⟩,
  ⟨848, 592, 8, 8, 48⟩,
  ⟨848, 768, 8, 8, 48⟩,
  ⟨848, 784, 8, 8, 48⟩,
  ⟨848, 832, 6, 8, 46⟩,
  ⟨848, 848, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range847Keys : erdos1011PriceS10A4L5Range847Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range847Domain 847 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range847Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range847Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range847 {R J : Nat}
    (hR : 847 ≤ R ∧ R < 849) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range847Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range847Keys erdos1011PriceS10A4L5Range847Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range847
