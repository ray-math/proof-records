import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range862Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range862Table : List Erdos1011PriceWitness := [
  ⟨862, 2, 6, 4, 50⟩,
  ⟨862, 4, 6, 6, 50⟩,
  ⟨862, 8, 6, 6, 50⟩,
  ⟨862, 10, 6, 6, 82⟩,
  ⟨862, 16, 6, 4, 50⟩,
  ⟨862, 18, 6, 6, 80⟩,
  ⟨862, 20, 6, 6, 82⟩,
  ⟨862, 64, 6, 2, 48⟩,
  ⟨862, 66, 6, 4, 80⟩,
  ⟨862, 68, 6, 6, 80⟩,
  ⟨862, 72, 6, 6, 80⟩,
  ⟨862, 74, 6, 6, 102⟩,
  ⟨862, 80, 6, 4, 80⟩,
  ⟨862, 82, 6, 6, 100⟩,
  ⟨862, 84, 6, 6, 102⟩,
  ⟨862, 256, 6, 6, 50⟩,
  ⟨862, 258, 6, 6, 82⟩,
  ⟨862, 260, 4, 8, 80⟩,
  ⟨862, 264, 4, 8, 80⟩,
  ⟨862, 266, 4, 8, 94⟩,
  ⟨862, 272, 6, 6, 82⟩,
  ⟨862, 274, 4, 8, 102⟩,
  ⟨862, 276, 4, 8, 94⟩,
  ⟨862, 320, 6, 6, 80⟩,
  ⟨862, 322, 6, 6, 102⟩,
  ⟨862, 324, 4, 8, 96⟩,
  ⟨862, 328, 4, 8, 96⟩,
  ⟨862, 330, 4, 8, 102⟩,
  ⟨862, 336, 6, 6, 102⟩,
  ⟨862, 338, 4, 8, 110⟩,
  ⟨862, 340, 4, 8, 102⟩,
  ⟨862, 512, 6, 6, 50⟩,
  ⟨862, 514, 6, 6, 82⟩,
  ⟨862, 516, 4, 8, 80⟩,
  ⟨862, 520, 4, 8, 80⟩,
  ⟨862, 522, 4, 8, 94⟩,
  ⟨862, 528, 6, 6, 82⟩,
  ⟨862, 530, 4, 8, 102⟩,
  ⟨862, 532, 4, 8, 94⟩,
  ⟨862, 576, 6, 6, 80⟩,
  ⟨862, 578, 6, 6, 102⟩,
  ⟨862, 580, 4, 8, 96⟩,
  ⟨862, 584, 4, 8, 96⟩,
  ⟨862, 586, 4, 8, 102⟩,
  ⟨862, 592, 6, 6, 102⟩,
  ⟨862, 594, 4, 8, 110⟩,
  ⟨862, 596, 4, 8, 102⟩,
  ⟨862, 768, 4, 8, 80⟩,
  ⟨862, 770, 4, 8, 94⟩,
  ⟨862, 772, 4, 8, 86⟩,
  ⟨862, 776, 4, 8, 86⟩,
  ⟨862, 778, 4, 8, 92⟩,
  ⟨862, 784, 4, 8, 94⟩,
  ⟨862, 786, 4, 8, 100⟩,
  ⟨862, 788, 4, 8, 92⟩,
  ⟨862, 832, 4, 8, 96⟩,
  ⟨862, 834, 4, 8, 102⟩,
  ⟨862, 836, 4, 8, 94⟩,
  ⟨862, 840, 4, 8, 94⟩,
  ⟨862, 848, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L7Range862Keys : erdos1011PriceS10A4L7Range862Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range862Domain 862 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range862Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range862Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range862 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range862Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range862Keys erdos1011PriceS10A4L7Range862Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range862
