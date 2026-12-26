import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range954J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 912))
def erdos1011PriceS10A4L5Range954J0Table : List Erdos1011PriceWitness := [
  ⟨954, 2, 6, 2, 48⟩,
  ⟨954, 8, 6, 4, 50⟩,
  ⟨954, 10, 6, 4, 80⟩,
  ⟨954, 16, 6, 4, 50⟩,
  ⟨954, 18, 6, 4, 80⟩,
  ⟨954, 32, 6, 6, 50⟩,
  ⟨954, 34, 6, 6, 80⟩,
  ⟨954, 40, 6, 6, 82⟩,
  ⟨954, 42, 6, 6, 102⟩,
  ⟨954, 48, 6, 6, 82⟩,
  ⟨954, 50, 6, 6, 102⟩,
  ⟨954, 128, 6, 6, 50⟩,
  ⟨954, 130, 6, 6, 80⟩,
  ⟨954, 136, 6, 6, 82⟩,
  ⟨954, 138, 6, 6, 102⟩,
  ⟨954, 144, 6, 6, 82⟩,
  ⟨954, 146, 6, 6, 102⟩,
  ⟨954, 160, 4, 8, 80⟩,
  ⟨954, 162, 4, 8, 96⟩,
  ⟨954, 168, 4, 8, 94⟩,
  ⟨954, 170, 4, 8, 102⟩,
  ⟨954, 176, 4, 8, 94⟩,
  ⟨954, 178, 4, 8, 102⟩,
  ⟨954, 256, 6, 6, 50⟩,
  ⟨954, 258, 6, 6, 80⟩,
  ⟨954, 264, 6, 6, 82⟩,
  ⟨954, 266, 6, 6, 102⟩,
  ⟨954, 272, 6, 6, 82⟩,
  ⟨954, 274, 6, 6, 102⟩,
  ⟨954, 288, 4, 8, 80⟩,
  ⟨954, 290, 4, 8, 96⟩,
  ⟨954, 296, 4, 8, 94⟩,
  ⟨954, 298, 4, 8, 102⟩,
  ⟨954, 304, 4, 8, 94⟩,
  ⟨954, 306, 4, 8, 102⟩,
  ⟨954, 384, 4, 8, 80⟩,
  ⟨954, 386, 4, 8, 96⟩,
  ⟨954, 392, 4, 8, 94⟩,
  ⟨954, 394, 4, 8, 102⟩,
  ⟨954, 400, 4, 8, 94⟩,
  ⟨954, 402, 4, 8, 102⟩,
  ⟨954, 416, 4, 8, 86⟩,
  ⟨954, 418, 4, 8, 94⟩,
  ⟨954, 424, 4, 8, 92⟩,
  ⟨954, 432, 4, 8, 92⟩,
  ⟨954, 512, 6, 6, 50⟩,
  ⟨954, 514, 6, 6, 80⟩,
  ⟨954, 520, 6, 6, 82⟩,
  ⟨954, 522, 6, 6, 102⟩,
  ⟨954, 528, 6, 6, 82⟩,
  ⟨954, 530, 6, 6, 102⟩,
  ⟨954, 544, 4, 8, 80⟩,
  ⟨954, 546, 4, 8, 96⟩,
  ⟨954, 552, 4, 8, 94⟩,
  ⟨954, 554, 4, 8, 102⟩,
  ⟨954, 560, 4, 8, 94⟩,
  ⟨954, 562, 4, 8, 102⟩,
  ⟨954, 640, 4, 8, 80⟩,
  ⟨954, 642, 4, 8, 96⟩,
  ⟨954, 648, 4, 8, 94⟩,
  ⟨954, 650, 4, 8, 102⟩,
  ⟨954, 656, 4, 8, 94⟩,
  ⟨954, 658, 4, 8, 102⟩,
  ⟨954, 672, 4, 8, 86⟩,
  ⟨954, 674, 4, 8, 94⟩,
  ⟨954, 680, 4, 8, 92⟩,
  ⟨954, 688, 4, 8, 92⟩,
  ⟨954, 768, 4, 8, 80⟩,
  ⟨954, 770, 4, 8, 96⟩,
  ⟨954, 776, 4, 8, 94⟩,
  ⟨954, 778, 4, 8, 102⟩,
  ⟨954, 784, 4, 8, 94⟩,
  ⟨954, 786, 4, 8, 102⟩,
  ⟨954, 800, 4, 8, 86⟩,
  ⟨954, 802, 4, 8, 94⟩,
  ⟨954, 808, 4, 8, 92⟩,
  ⟨954, 816, 4, 8, 92⟩,
  ⟨954, 896, 4, 8, 86⟩,
  ⟨954, 898, 4, 8, 94⟩,
  ⟨954, 904, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range954J0Keys : erdos1011PriceS10A4L5Range954J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range954J0Domain 954 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range954J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range954J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range954J0 {R J : Nat}
    (hR : 954 ≤ R ∧ R < 955) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 912)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range954J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range954J0Keys erdos1011PriceS10A4L5Range954J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range954J0
