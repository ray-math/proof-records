import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range949J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 912))
def erdos1011PriceS10A4L5Range949J0Table : List Erdos1011PriceWitness := [
  ⟨949, 1, 6, 4, 50⟩,
  ⟨949, 4, 6, 2, 48⟩,
  ⟨949, 5, 6, 4, 80⟩,
  ⟨949, 16, 6, 4, 50⟩,
  ⟨949, 20, 6, 4, 80⟩,
  ⟨949, 32, 6, 6, 50⟩,
  ⟨949, 33, 6, 6, 82⟩,
  ⟨949, 36, 6, 6, 80⟩,
  ⟨949, 37, 6, 6, 102⟩,
  ⟨949, 48, 6, 6, 82⟩,
  ⟨949, 52, 6, 6, 102⟩,
  ⟨949, 128, 6, 6, 50⟩,
  ⟨949, 129, 6, 6, 82⟩,
  ⟨949, 132, 6, 6, 80⟩,
  ⟨949, 133, 6, 6, 102⟩,
  ⟨949, 144, 6, 6, 82⟩,
  ⟨949, 148, 6, 6, 102⟩,
  ⟨949, 160, 4, 8, 80⟩,
  ⟨949, 161, 4, 8, 94⟩,
  ⟨949, 164, 4, 8, 96⟩,
  ⟨949, 165, 4, 8, 102⟩,
  ⟨949, 176, 4, 8, 94⟩,
  ⟨949, 180, 4, 8, 102⟩,
  ⟨949, 256, 6, 6, 50⟩,
  ⟨949, 257, 6, 6, 82⟩,
  ⟨949, 260, 6, 6, 80⟩,
  ⟨949, 261, 6, 6, 102⟩,
  ⟨949, 272, 6, 6, 82⟩,
  ⟨949, 276, 6, 6, 102⟩,
  ⟨949, 288, 4, 8, 80⟩,
  ⟨949, 289, 4, 8, 94⟩,
  ⟨949, 292, 4, 8, 96⟩,
  ⟨949, 293, 4, 8, 102⟩,
  ⟨949, 304, 4, 8, 94⟩,
  ⟨949, 308, 4, 8, 102⟩,
  ⟨949, 384, 4, 8, 80⟩,
  ⟨949, 385, 4, 8, 94⟩,
  ⟨949, 388, 4, 8, 96⟩,
  ⟨949, 389, 4, 8, 102⟩,
  ⟨949, 400, 4, 8, 94⟩,
  ⟨949, 404, 4, 8, 102⟩,
  ⟨949, 416, 4, 8, 86⟩,
  ⟨949, 417, 4, 8, 92⟩,
  ⟨949, 420, 4, 8, 94⟩,
  ⟨949, 432, 4, 8, 92⟩,
  ⟨949, 512, 6, 6, 50⟩,
  ⟨949, 513, 6, 6, 82⟩,
  ⟨949, 516, 6, 6, 80⟩,
  ⟨949, 517, 6, 6, 102⟩,
  ⟨949, 528, 6, 6, 82⟩,
  ⟨949, 532, 6, 6, 102⟩,
  ⟨949, 544, 4, 8, 80⟩,
  ⟨949, 545, 4, 8, 94⟩,
  ⟨949, 548, 4, 8, 96⟩,
  ⟨949, 549, 4, 8, 102⟩,
  ⟨949, 560, 4, 8, 94⟩,
  ⟨949, 564, 4, 8, 102⟩,
  ⟨949, 640, 4, 8, 80⟩,
  ⟨949, 641, 4, 8, 94⟩,
  ⟨949, 644, 4, 8, 96⟩,
  ⟨949, 645, 4, 8, 102⟩,
  ⟨949, 656, 4, 8, 94⟩,
  ⟨949, 660, 4, 8, 102⟩,
  ⟨949, 672, 4, 8, 86⟩,
  ⟨949, 673, 4, 8, 92⟩,
  ⟨949, 676, 4, 8, 94⟩,
  ⟨949, 688, 4, 8, 92⟩,
  ⟨949, 768, 4, 8, 80⟩,
  ⟨949, 769, 4, 8, 94⟩,
  ⟨949, 772, 4, 8, 96⟩,
  ⟨949, 773, 4, 8, 102⟩,
  ⟨949, 784, 4, 8, 94⟩,
  ⟨949, 788, 4, 8, 102⟩,
  ⟨949, 800, 4, 8, 86⟩,
  ⟨949, 801, 4, 8, 92⟩,
  ⟨949, 804, 4, 8, 94⟩,
  ⟨949, 816, 4, 8, 92⟩,
  ⟨949, 896, 4, 8, 86⟩,
  ⟨949, 897, 4, 8, 92⟩,
  ⟨949, 900, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range949J0Keys : erdos1011PriceS10A4L5Range949J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range949J0Domain 949 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range949J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range949J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range949J0 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 912)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range949J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range949J0Keys erdos1011PriceS10A4L5Range949J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range949J0
