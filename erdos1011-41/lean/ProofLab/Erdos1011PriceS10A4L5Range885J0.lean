import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range885J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A4L5Range885J0Table : List Erdos1011PriceWitness := [
  ⟨885, 1, 6, 4, 50⟩,
  ⟨885, 4, 6, 2, 48⟩,
  ⟨885, 5, 6, 4, 80⟩,
  ⟨885, 16, 6, 4, 50⟩,
  ⟨885, 20, 6, 4, 80⟩,
  ⟨885, 32, 6, 6, 50⟩,
  ⟨885, 33, 6, 6, 82⟩,
  ⟨885, 36, 6, 6, 80⟩,
  ⟨885, 37, 6, 6, 102⟩,
  ⟨885, 48, 6, 6, 82⟩,
  ⟨885, 52, 6, 6, 102⟩,
  ⟨885, 64, 6, 6, 50⟩,
  ⟨885, 65, 6, 6, 82⟩,
  ⟨885, 68, 6, 6, 80⟩,
  ⟨885, 69, 6, 6, 102⟩,
  ⟨885, 80, 6, 6, 82⟩,
  ⟨885, 84, 6, 6, 102⟩,
  ⟨885, 96, 4, 8, 80⟩,
  ⟨885, 97, 4, 8, 94⟩,
  ⟨885, 100, 4, 8, 96⟩,
  ⟨885, 101, 4, 8, 102⟩,
  ⟨885, 112, 4, 8, 94⟩,
  ⟨885, 116, 4, 8, 102⟩,
  ⟨885, 256, 6, 6, 50⟩,
  ⟨885, 257, 6, 6, 82⟩,
  ⟨885, 260, 6, 6, 80⟩,
  ⟨885, 261, 6, 6, 102⟩,
  ⟨885, 272, 6, 6, 82⟩,
  ⟨885, 276, 6, 6, 102⟩,
  ⟨885, 288, 4, 8, 80⟩,
  ⟨885, 289, 4, 8, 94⟩,
  ⟨885, 292, 4, 8, 96⟩,
  ⟨885, 293, 4, 8, 102⟩,
  ⟨885, 304, 4, 8, 94⟩,
  ⟨885, 308, 4, 8, 102⟩,
  ⟨885, 320, 4, 8, 80⟩,
  ⟨885, 321, 4, 8, 94⟩,
  ⟨885, 324, 4, 8, 96⟩,
  ⟨885, 325, 4, 8, 102⟩,
  ⟨885, 336, 4, 8, 94⟩,
  ⟨885, 340, 4, 8, 102⟩,
  ⟨885, 352, 4, 8, 86⟩,
  ⟨885, 353, 4, 8, 92⟩,
  ⟨885, 356, 4, 8, 94⟩,
  ⟨885, 368, 4, 8, 92⟩,
  ⟨885, 512, 6, 6, 50⟩,
  ⟨885, 513, 6, 6, 82⟩,
  ⟨885, 516, 6, 6, 80⟩,
  ⟨885, 517, 6, 6, 102⟩,
  ⟨885, 528, 6, 6, 82⟩,
  ⟨885, 532, 6, 6, 102⟩,
  ⟨885, 544, 4, 8, 80⟩,
  ⟨885, 545, 4, 8, 94⟩,
  ⟨885, 548, 4, 8, 96⟩,
  ⟨885, 549, 4, 8, 102⟩,
  ⟨885, 560, 4, 8, 94⟩,
  ⟨885, 564, 4, 8, 102⟩,
  ⟨885, 576, 4, 8, 80⟩,
  ⟨885, 577, 4, 8, 94⟩,
  ⟨885, 580, 4, 8, 96⟩,
  ⟨885, 581, 4, 8, 102⟩,
  ⟨885, 592, 4, 8, 94⟩,
  ⟨885, 596, 4, 8, 102⟩,
  ⟨885, 608, 4, 8, 86⟩,
  ⟨885, 609, 4, 8, 92⟩,
  ⟨885, 612, 4, 8, 94⟩,
  ⟨885, 624, 4, 8, 92⟩,
  ⟨885, 768, 4, 8, 80⟩,
  ⟨885, 769, 4, 8, 94⟩,
  ⟨885, 772, 4, 8, 96⟩,
  ⟨885, 773, 4, 8, 102⟩,
  ⟨885, 784, 4, 8, 94⟩,
  ⟨885, 788, 4, 8, 102⟩,
  ⟨885, 800, 4, 8, 86⟩,
  ⟨885, 801, 4, 8, 92⟩,
  ⟨885, 804, 4, 8, 94⟩,
  ⟨885, 816, 4, 8, 92⟩,
  ⟨885, 832, 4, 8, 86⟩,
  ⟨885, 833, 4, 8, 92⟩,
  ⟨885, 836, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range885J0Keys : erdos1011PriceS10A4L5Range885J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range885J0Domain 885 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range885J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range885J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range885J0 {R J : Nat}
    (hR : 885 ≤ R ∧ R < 886) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range885J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range885J0Keys erdos1011PriceS10A4L5Range885J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range885J0
