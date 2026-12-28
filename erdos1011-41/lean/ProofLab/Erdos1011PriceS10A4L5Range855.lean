import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range855Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range855Table : List Erdos1011PriceWitness := [
  ⟨855, 1, 6, 6, 52⟩,
  ⟨855, 2, 6, 6, 52⟩,
  ⟨855, 4, 6, 4, 52⟩,
  ⟨855, 5, 6, 6, 84⟩,
  ⟨855, 16, 6, 4, 52⟩,
  ⟨855, 18, 6, 6, 84⟩,
  ⟨855, 20, 6, 6, 84⟩,
  ⟨855, 64, 6, 6, 52⟩,
  ⟨855, 65, 6, 8, 82⟩,
  ⟨855, 66, 6, 8, 82⟩,
  ⟨855, 68, 6, 6, 84⟩,
  ⟨855, 69, 6, 8, 102⟩,
  ⟨855, 80, 6, 6, 84⟩,
  ⟨855, 82, 6, 8, 102⟩,
  ⟨855, 84, 6, 8, 104⟩,
  ⟨855, 256, 6, 6, 52⟩,
  ⟨855, 257, 6, 8, 82⟩,
  ⟨855, 258, 6, 8, 82⟩,
  ⟨855, 260, 6, 6, 84⟩,
  ⟨855, 261, 6, 8, 102⟩,
  ⟨855, 272, 6, 6, 84⟩,
  ⟨855, 274, 6, 8, 102⟩,
  ⟨855, 276, 6, 8, 104⟩,
  ⟨855, 320, 6, 8, 82⟩,
  ⟨855, 321, 4, 8, 96⟩,
  ⟨855, 322, 4, 8, 96⟩,
  ⟨855, 324, 6, 8, 102⟩,
  ⟨855, 325, 4, 8, 102⟩,
  ⟨855, 336, 6, 8, 102⟩,
  ⟨855, 338, 4, 8, 102⟩,
  ⟨855, 340, 4, 8, 110⟩,
  ⟨855, 512, 6, 6, 52⟩,
  ⟨855, 513, 6, 8, 82⟩,
  ⟨855, 514, 6, 8, 82⟩,
  ⟨855, 516, 6, 6, 84⟩,
  ⟨855, 517, 6, 8, 102⟩,
  ⟨855, 528, 6, 6, 84⟩,
  ⟨855, 530, 6, 8, 102⟩,
  ⟨855, 532, 6, 8, 104⟩,
  ⟨855, 576, 6, 8, 82⟩,
  ⟨855, 577, 4, 8, 96⟩,
  ⟨855, 578, 4, 8, 96⟩,
  ⟨855, 580, 6, 8, 102⟩,
  ⟨855, 581, 4, 8, 102⟩,
  ⟨855, 592, 6, 8, 102⟩,
  ⟨855, 594, 4, 8, 102⟩,
  ⟨855, 596, 4, 8, 110⟩,
  ⟨855, 768, 6, 8, 82⟩,
  ⟨855, 769, 4, 8, 96⟩,
  ⟨855, 770, 4, 8, 96⟩,
  ⟨855, 772, 6, 8, 102⟩,
  ⟨855, 773, 4, 8, 102⟩,
  ⟨855, 784, 6, 8, 102⟩,
  ⟨855, 786, 4, 8, 102⟩,
  ⟨855, 788, 4, 8, 110⟩,
  ⟨855, 832, 4, 8, 96⟩,
  ⟨855, 833, 4, 8, 94⟩,
  ⟨855, 834, 4, 8, 94⟩,
  ⟨855, 836, 4, 8, 102⟩,
  ⟨855, 848, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range855Keys : erdos1011PriceS10A4L5Range855Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range855Domain 855 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range855Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range855Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range855 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 856) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range855Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range855Keys erdos1011PriceS10A4L5Range855Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range855
