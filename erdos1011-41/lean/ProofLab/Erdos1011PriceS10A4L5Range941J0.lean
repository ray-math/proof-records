import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range941J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 904))
def erdos1011PriceS10A4L5Range941J0Table : List Erdos1011PriceWitness := [
  ⟨941, 1, 6, 2, 48⟩,
  ⟨941, 4, 6, 4, 50⟩,
  ⟨941, 5, 6, 4, 80⟩,
  ⟨941, 8, 6, 4, 50⟩,
  ⟨941, 9, 6, 4, 80⟩,
  ⟨941, 32, 6, 6, 50⟩,
  ⟨941, 33, 6, 6, 80⟩,
  ⟨941, 36, 6, 6, 82⟩,
  ⟨941, 37, 6, 6, 102⟩,
  ⟨941, 40, 6, 6, 82⟩,
  ⟨941, 41, 6, 6, 102⟩,
  ⟨941, 128, 6, 6, 50⟩,
  ⟨941, 129, 6, 6, 80⟩,
  ⟨941, 132, 6, 6, 82⟩,
  ⟨941, 133, 6, 6, 102⟩,
  ⟨941, 136, 6, 6, 82⟩,
  ⟨941, 137, 6, 6, 102⟩,
  ⟨941, 160, 4, 8, 80⟩,
  ⟨941, 161, 4, 8, 96⟩,
  ⟨941, 164, 4, 8, 94⟩,
  ⟨941, 165, 4, 8, 102⟩,
  ⟨941, 168, 4, 8, 94⟩,
  ⟨941, 169, 4, 8, 102⟩,
  ⟨941, 256, 6, 6, 50⟩,
  ⟨941, 257, 6, 6, 80⟩,
  ⟨941, 260, 6, 6, 82⟩,
  ⟨941, 261, 6, 6, 102⟩,
  ⟨941, 264, 6, 6, 82⟩,
  ⟨941, 265, 6, 6, 102⟩,
  ⟨941, 288, 4, 8, 80⟩,
  ⟨941, 289, 4, 8, 96⟩,
  ⟨941, 292, 4, 8, 94⟩,
  ⟨941, 293, 4, 8, 102⟩,
  ⟨941, 296, 4, 8, 94⟩,
  ⟨941, 297, 4, 8, 102⟩,
  ⟨941, 384, 4, 8, 80⟩,
  ⟨941, 385, 4, 8, 96⟩,
  ⟨941, 388, 4, 8, 94⟩,
  ⟨941, 389, 4, 8, 102⟩,
  ⟨941, 392, 4, 8, 94⟩,
  ⟨941, 393, 4, 8, 102⟩,
  ⟨941, 416, 4, 8, 86⟩,
  ⟨941, 417, 4, 8, 94⟩,
  ⟨941, 420, 4, 8, 92⟩,
  ⟨941, 424, 4, 8, 92⟩,
  ⟨941, 512, 6, 6, 50⟩,
  ⟨941, 513, 6, 6, 80⟩,
  ⟨941, 516, 6, 6, 82⟩,
  ⟨941, 517, 6, 6, 102⟩,
  ⟨941, 520, 6, 6, 82⟩,
  ⟨941, 521, 6, 6, 102⟩,
  ⟨941, 544, 4, 8, 80⟩,
  ⟨941, 545, 4, 8, 96⟩,
  ⟨941, 548, 4, 8, 94⟩,
  ⟨941, 549, 4, 8, 102⟩,
  ⟨941, 552, 4, 8, 94⟩,
  ⟨941, 553, 4, 8, 102⟩,
  ⟨941, 640, 4, 8, 80⟩,
  ⟨941, 641, 4, 8, 96⟩,
  ⟨941, 644, 4, 8, 94⟩,
  ⟨941, 645, 4, 8, 102⟩,
  ⟨941, 648, 4, 8, 94⟩,
  ⟨941, 649, 4, 8, 102⟩,
  ⟨941, 672, 4, 8, 86⟩,
  ⟨941, 673, 4, 8, 94⟩,
  ⟨941, 676, 4, 8, 92⟩,
  ⟨941, 680, 4, 8, 92⟩,
  ⟨941, 768, 4, 8, 80⟩,
  ⟨941, 769, 4, 8, 96⟩,
  ⟨941, 772, 4, 8, 94⟩,
  ⟨941, 773, 4, 8, 102⟩,
  ⟨941, 776, 4, 8, 94⟩,
  ⟨941, 777, 4, 8, 102⟩,
  ⟨941, 800, 4, 8, 86⟩,
  ⟨941, 801, 4, 8, 94⟩,
  ⟨941, 804, 4, 8, 92⟩,
  ⟨941, 808, 4, 8, 92⟩,
  ⟨941, 896, 4, 8, 86⟩,
  ⟨941, 897, 4, 8, 94⟩,
  ⟨941, 900, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range941J0Keys : erdos1011PriceS10A4L5Range941J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range941J0Domain 941 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range941J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range941J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range941J0 {R J : Nat}
    (hR : 941 ≤ R ∧ R < 942) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 904)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range941J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range941J0Keys erdos1011PriceS10A4L5Range941J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range941J0
