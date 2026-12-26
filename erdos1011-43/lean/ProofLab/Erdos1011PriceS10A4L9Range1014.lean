import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range1014Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range1014Table : List Erdos1011PriceWitness := [
  ⟨1014, 2, 4, 2, 40⟩,
  ⟨1014, 4, 4, 2, 40⟩,
  ⟨1014, 16, 4, 2, 40⟩,
  ⟨1014, 18, 4, 4, 64⟩,
  ⟨1014, 20, 4, 4, 66⟩,
  ⟨1014, 32, 4, 4, 40⟩,
  ⟨1014, 34, 4, 4, 66⟩,
  ⟨1014, 36, 4, 4, 66⟩,
  ⟨1014, 64, 4, 4, 40⟩,
  ⟨1014, 66, 4, 4, 66⟩,
  ⟨1014, 68, 4, 4, 66⟩,
  ⟨1014, 80, 4, 4, 66⟩,
  ⟨1014, 82, 4, 6, 84⟩,
  ⟨1014, 84, 4, 6, 86⟩,
  ⟨1014, 128, 4, 4, 40⟩,
  ⟨1014, 130, 4, 4, 66⟩,
  ⟨1014, 132, 4, 4, 66⟩,
  ⟨1014, 144, 4, 4, 66⟩,
  ⟨1014, 146, 3, 6, 84⟩,
  ⟨1014, 148, 3, 6, 86⟩,
  ⟨1014, 160, 3, 6, 66⟩,
  ⟨1014, 162, 3, 6, 82⟩,
  ⟨1014, 164, 3, 6, 82⟩,
  ⟨1014, 256, 4, 2, 40⟩,
  ⟨1014, 258, 4, 4, 66⟩,
  ⟨1014, 260, 4, 4, 64⟩,
  ⟨1014, 272, 4, 4, 64⟩,
  ⟨1014, 274, 4, 4, 84⟩,
  ⟨1014, 276, 4, 4, 84⟩,
  ⟨1014, 288, 4, 4, 66⟩,
  ⟨1014, 290, 3, 6, 86⟩,
  ⟨1014, 292, 3, 6, 84⟩,
  ⟨1014, 320, 4, 4, 66⟩,
  ⟨1014, 322, 4, 6, 86⟩,
  ⟨1014, 324, 4, 6, 84⟩,
  ⟨1014, 336, 4, 6, 84⟩,
  ⟨1014, 338, 3, 6, 98⟩,
  ⟨1014, 340, 3, 6, 98⟩,
  ⟨1014, 512, 4, 4, 40⟩,
  ⟨1014, 514, 4, 4, 66⟩,
  ⟨1014, 516, 4, 4, 66⟩,
  ⟨1014, 528, 4, 4, 66⟩,
  ⟨1014, 530, 3, 6, 82⟩,
  ⟨1014, 532, 3, 6, 84⟩,
  ⟨1014, 544, 3, 6, 64⟩,
  ⟨1014, 546, 3, 6, 80⟩,
  ⟨1014, 548, 3, 6, 80⟩,
  ⟨1014, 576, 3, 6, 66⟩,
  ⟨1014, 578, 3, 6, 82⟩,
  ⟨1014, 580, 3, 6, 82⟩,
  ⟨1014, 592, 3, 6, 82⟩,
  ⟨1014, 594, 3, 6, 94⟩,
  ⟨1014, 596, 3, 8, 94⟩,
  ⟨1014, 640, 3, 6, 64⟩,
  ⟨1014, 642, 3, 6, 80⟩,
  ⟨1014, 644, 3, 6, 80⟩,
  ⟨1014, 656, 3, 6, 80⟩,
  ⟨1014, 658, 2, 6, 92⟩,
  ⟨1014, 660, 3, 8, 92⟩,
  ⟨1014, 672, 3, 8, 78⟩,
  ⟨1014, 674, 2, 8, 88⟩,
  ⟨1014, 676, 2, 8, 88⟩,
  ⟨1014, 768, 4, 4, 66⟩,
  ⟨1014, 770, 3, 6, 84⟩,
  ⟨1014, 772, 3, 6, 82⟩,
  ⟨1014, 784, 3, 6, 82⟩,
  ⟨1014, 786, 3, 6, 94⟩,
  ⟨1014, 788, 3, 6, 94⟩,
  ⟨1014, 800, 3, 6, 80⟩,
  ⟨1014, 802, 3, 8, 92⟩,
  ⟨1014, 804, 2, 6, 92⟩,
  ⟨1014, 832, 3, 6, 82⟩,
  ⟨1014, 834, 3, 8, 94⟩,
  ⟨1014, 836, 3, 6, 94⟩,
  ⟨1014, 848, 3, 6, 94⟩]

theorem erdos1011PriceS10A4L9Range1014Keys : erdos1011PriceS10A4L9Range1014Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range1014Domain 1014 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range1014Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range1014Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range1014 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1014Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1014Keys erdos1011PriceS10A4L9Range1014Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range1014
