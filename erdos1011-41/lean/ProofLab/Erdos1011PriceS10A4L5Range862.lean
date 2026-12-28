import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range862Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range862Table : List Erdos1011PriceWitness := [
  ⟨862, 2, 6, 4, 52⟩,
  ⟨862, 4, 6, 6, 52⟩,
  ⟨862, 8, 6, 6, 52⟩,
  ⟨862, 10, 6, 6, 84⟩,
  ⟨862, 16, 6, 4, 52⟩,
  ⟨862, 18, 6, 6, 84⟩,
  ⟨862, 20, 6, 6, 84⟩,
  ⟨862, 64, 6, 6, 52⟩,
  ⟨862, 66, 6, 6, 84⟩,
  ⟨862, 68, 6, 8, 82⟩,
  ⟨862, 72, 6, 8, 82⟩,
  ⟨862, 74, 6, 8, 102⟩,
  ⟨862, 80, 6, 6, 84⟩,
  ⟨862, 82, 6, 8, 104⟩,
  ⟨862, 84, 6, 8, 102⟩,
  ⟨862, 256, 6, 6, 52⟩,
  ⟨862, 258, 6, 6, 84⟩,
  ⟨862, 260, 6, 8, 82⟩,
  ⟨862, 264, 6, 8, 82⟩,
  ⟨862, 266, 6, 8, 102⟩,
  ⟨862, 272, 6, 6, 84⟩,
  ⟨862, 274, 6, 8, 104⟩,
  ⟨862, 276, 6, 8, 102⟩,
  ⟨862, 320, 6, 8, 82⟩,
  ⟨862, 322, 6, 8, 102⟩,
  ⟨862, 324, 4, 8, 96⟩,
  ⟨862, 328, 4, 8, 96⟩,
  ⟨862, 330, 4, 8, 102⟩,
  ⟨862, 336, 6, 8, 102⟩,
  ⟨862, 338, 4, 8, 110⟩,
  ⟨862, 340, 4, 8, 102⟩,
  ⟨862, 512, 6, 6, 52⟩,
  ⟨862, 514, 6, 6, 84⟩,
  ⟨862, 516, 6, 8, 82⟩,
  ⟨862, 520, 6, 8, 82⟩,
  ⟨862, 522, 6, 8, 102⟩,
  ⟨862, 528, 6, 6, 84⟩,
  ⟨862, 530, 6, 8, 104⟩,
  ⟨862, 532, 6, 8, 102⟩,
  ⟨862, 576, 6, 8, 82⟩,
  ⟨862, 578, 6, 8, 102⟩,
  ⟨862, 580, 4, 8, 96⟩,
  ⟨862, 584, 4, 8, 96⟩,
  ⟨862, 586, 4, 8, 102⟩,
  ⟨862, 592, 6, 8, 102⟩,
  ⟨862, 594, 4, 8, 110⟩,
  ⟨862, 596, 4, 8, 102⟩,
  ⟨862, 768, 6, 8, 82⟩,
  ⟨862, 770, 6, 8, 102⟩,
  ⟨862, 772, 4, 8, 96⟩,
  ⟨862, 776, 4, 8, 96⟩,
  ⟨862, 778, 4, 8, 102⟩,
  ⟨862, 784, 6, 8, 102⟩,
  ⟨862, 786, 4, 8, 110⟩,
  ⟨862, 788, 4, 8, 102⟩,
  ⟨862, 832, 4, 8, 96⟩,
  ⟨862, 834, 4, 8, 102⟩,
  ⟨862, 836, 4, 8, 94⟩,
  ⟨862, 840, 4, 8, 94⟩,
  ⟨862, 848, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range862Keys : erdos1011PriceS10A4L5Range862Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range862Domain 862 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range862Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range862Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range862 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range862Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range862Keys erdos1011PriceS10A4L5Range862Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range862
