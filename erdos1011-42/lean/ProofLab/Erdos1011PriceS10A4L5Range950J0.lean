import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range950J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 912))
def erdos1011PriceS10A4L5Range950J0Table : List Erdos1011PriceWitness := [
  ⟨950, 2, 6, 4, 50⟩,
  ⟨950, 4, 6, 4, 50⟩,
  ⟨950, 16, 6, 2, 48⟩,
  ⟨950, 18, 6, 4, 80⟩,
  ⟨950, 20, 6, 4, 80⟩,
  ⟨950, 32, 6, 6, 50⟩,
  ⟨950, 34, 6, 6, 82⟩,
  ⟨950, 36, 6, 6, 82⟩,
  ⟨950, 48, 6, 6, 80⟩,
  ⟨950, 50, 6, 6, 102⟩,
  ⟨950, 52, 6, 6, 102⟩,
  ⟨950, 128, 6, 6, 50⟩,
  ⟨950, 130, 6, 6, 82⟩,
  ⟨950, 132, 6, 6, 82⟩,
  ⟨950, 144, 6, 6, 80⟩,
  ⟨950, 146, 6, 6, 102⟩,
  ⟨950, 148, 6, 6, 102⟩,
  ⟨950, 160, 4, 8, 80⟩,
  ⟨950, 162, 4, 8, 94⟩,
  ⟨950, 164, 4, 8, 94⟩,
  ⟨950, 176, 4, 8, 96⟩,
  ⟨950, 178, 4, 8, 102⟩,
  ⟨950, 180, 4, 8, 102⟩,
  ⟨950, 256, 6, 6, 50⟩,
  ⟨950, 258, 6, 6, 82⟩,
  ⟨950, 260, 6, 6, 82⟩,
  ⟨950, 272, 6, 6, 80⟩,
  ⟨950, 274, 6, 6, 102⟩,
  ⟨950, 276, 6, 6, 102⟩,
  ⟨950, 288, 4, 8, 80⟩,
  ⟨950, 290, 4, 8, 94⟩,
  ⟨950, 292, 4, 8, 94⟩,
  ⟨950, 304, 4, 8, 96⟩,
  ⟨950, 306, 4, 8, 102⟩,
  ⟨950, 308, 4, 8, 102⟩,
  ⟨950, 384, 4, 8, 80⟩,
  ⟨950, 386, 4, 8, 94⟩,
  ⟨950, 388, 4, 8, 94⟩,
  ⟨950, 400, 4, 8, 96⟩,
  ⟨950, 402, 4, 8, 102⟩,
  ⟨950, 404, 4, 8, 102⟩,
  ⟨950, 416, 4, 8, 86⟩,
  ⟨950, 418, 4, 8, 92⟩,
  ⟨950, 420, 4, 8, 92⟩,
  ⟨950, 432, 4, 8, 94⟩,
  ⟨950, 512, 6, 6, 50⟩,
  ⟨950, 514, 6, 6, 82⟩,
  ⟨950, 516, 6, 6, 82⟩,
  ⟨950, 528, 6, 6, 80⟩,
  ⟨950, 530, 6, 6, 102⟩,
  ⟨950, 532, 6, 6, 102⟩,
  ⟨950, 544, 4, 8, 80⟩,
  ⟨950, 546, 4, 8, 94⟩,
  ⟨950, 548, 4, 8, 94⟩,
  ⟨950, 560, 4, 8, 96⟩,
  ⟨950, 562, 4, 8, 102⟩,
  ⟨950, 564, 4, 8, 102⟩,
  ⟨950, 640, 4, 8, 80⟩,
  ⟨950, 642, 4, 8, 94⟩,
  ⟨950, 644, 4, 8, 94⟩,
  ⟨950, 656, 4, 8, 96⟩,
  ⟨950, 658, 4, 8, 102⟩,
  ⟨950, 660, 4, 8, 102⟩,
  ⟨950, 672, 4, 8, 86⟩,
  ⟨950, 674, 4, 8, 92⟩,
  ⟨950, 676, 4, 8, 92⟩,
  ⟨950, 688, 4, 8, 94⟩,
  ⟨950, 768, 4, 8, 80⟩,
  ⟨950, 770, 4, 8, 94⟩,
  ⟨950, 772, 4, 8, 94⟩,
  ⟨950, 784, 4, 8, 96⟩,
  ⟨950, 786, 4, 8, 102⟩,
  ⟨950, 788, 4, 8, 102⟩,
  ⟨950, 800, 4, 8, 86⟩,
  ⟨950, 802, 4, 8, 92⟩,
  ⟨950, 804, 4, 8, 92⟩,
  ⟨950, 816, 4, 8, 94⟩,
  ⟨950, 896, 4, 8, 86⟩,
  ⟨950, 898, 4, 8, 92⟩,
  ⟨950, 900, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range950J0Keys : erdos1011PriceS10A4L5Range950J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range950J0Domain 950 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range950J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range950J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range950J0 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 951) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 912)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range950J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range950J0Keys erdos1011PriceS10A4L5Range950J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range950J0
