import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range762J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 720))
def erdos1011PriceS10A4L5Range762J0Table : List Erdos1011PriceWitness := [
  ⟨762, 2, 6, 2, 48⟩,
  ⟨762, 8, 6, 4, 50⟩,
  ⟨762, 10, 6, 4, 80⟩,
  ⟨762, 16, 6, 4, 50⟩,
  ⟨762, 18, 6, 4, 80⟩,
  ⟨762, 32, 6, 6, 50⟩,
  ⟨762, 34, 6, 6, 80⟩,
  ⟨762, 40, 6, 6, 82⟩,
  ⟨762, 42, 6, 6, 102⟩,
  ⟨762, 48, 6, 6, 82⟩,
  ⟨762, 50, 6, 6, 102⟩,
  ⟨762, 64, 6, 6, 50⟩,
  ⟨762, 66, 6, 6, 80⟩,
  ⟨762, 72, 6, 6, 82⟩,
  ⟨762, 74, 6, 6, 102⟩,
  ⟨762, 80, 6, 6, 82⟩,
  ⟨762, 82, 6, 6, 102⟩,
  ⟨762, 96, 4, 8, 80⟩,
  ⟨762, 98, 4, 8, 96⟩,
  ⟨762, 104, 4, 8, 94⟩,
  ⟨762, 106, 4, 8, 102⟩,
  ⟨762, 112, 4, 8, 94⟩,
  ⟨762, 114, 4, 8, 102⟩,
  ⟨762, 128, 6, 6, 50⟩,
  ⟨762, 130, 6, 6, 80⟩,
  ⟨762, 136, 6, 6, 82⟩,
  ⟨762, 138, 6, 6, 102⟩,
  ⟨762, 144, 6, 6, 82⟩,
  ⟨762, 146, 6, 6, 102⟩,
  ⟨762, 160, 4, 8, 80⟩,
  ⟨762, 162, 4, 8, 96⟩,
  ⟨762, 168, 4, 8, 94⟩,
  ⟨762, 170, 4, 8, 102⟩,
  ⟨762, 176, 4, 8, 94⟩,
  ⟨762, 178, 4, 8, 102⟩,
  ⟨762, 192, 4, 8, 80⟩,
  ⟨762, 194, 4, 8, 96⟩,
  ⟨762, 200, 4, 8, 94⟩,
  ⟨762, 202, 4, 8, 102⟩,
  ⟨762, 208, 4, 8, 94⟩,
  ⟨762, 210, 4, 8, 102⟩,
  ⟨762, 224, 4, 8, 86⟩,
  ⟨762, 226, 4, 8, 94⟩,
  ⟨762, 232, 4, 8, 92⟩,
  ⟨762, 240, 4, 8, 92⟩,
  ⟨762, 512, 6, 6, 50⟩,
  ⟨762, 514, 6, 6, 80⟩,
  ⟨762, 520, 6, 6, 82⟩,
  ⟨762, 522, 6, 6, 102⟩,
  ⟨762, 528, 6, 6, 82⟩,
  ⟨762, 530, 6, 6, 102⟩,
  ⟨762, 544, 4, 8, 80⟩,
  ⟨762, 546, 4, 8, 96⟩,
  ⟨762, 552, 4, 8, 94⟩,
  ⟨762, 554, 4, 8, 102⟩,
  ⟨762, 560, 4, 8, 94⟩,
  ⟨762, 562, 4, 8, 102⟩,
  ⟨762, 576, 4, 8, 80⟩,
  ⟨762, 578, 4, 8, 96⟩,
  ⟨762, 584, 4, 8, 94⟩,
  ⟨762, 586, 4, 8, 102⟩,
  ⟨762, 592, 4, 8, 94⟩,
  ⟨762, 594, 4, 8, 102⟩,
  ⟨762, 608, 4, 8, 86⟩,
  ⟨762, 610, 4, 8, 94⟩,
  ⟨762, 616, 4, 8, 92⟩,
  ⟨762, 624, 4, 8, 92⟩,
  ⟨762, 640, 4, 8, 80⟩,
  ⟨762, 642, 4, 8, 96⟩,
  ⟨762, 648, 4, 8, 94⟩,
  ⟨762, 650, 4, 8, 102⟩,
  ⟨762, 656, 4, 8, 94⟩,
  ⟨762, 658, 4, 8, 102⟩,
  ⟨762, 672, 4, 8, 86⟩,
  ⟨762, 674, 4, 8, 94⟩,
  ⟨762, 680, 4, 8, 92⟩,
  ⟨762, 688, 4, 8, 92⟩,
  ⟨762, 704, 4, 8, 86⟩,
  ⟨762, 706, 4, 8, 94⟩,
  ⟨762, 712, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range762J0Keys : erdos1011PriceS10A4L5Range762J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range762J0Domain 762 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range762J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range762J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range762J0 {R J : Nat}
    (hR : 762 ≤ R ∧ R < 763) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 720)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range762J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range762J0Keys erdos1011PriceS10A4L5Range762J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range762J0
