import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range939J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 904))
def erdos1011PriceS10A4L5Range939J0Table : List Erdos1011PriceWitness := [
  ⟨939, 1, 6, 4, 50⟩,
  ⟨939, 2, 6, 4, 50⟩,
  ⟨939, 8, 6, 2, 48⟩,
  ⟨939, 9, 6, 4, 80⟩,
  ⟨939, 10, 6, 4, 80⟩,
  ⟨939, 32, 6, 6, 50⟩,
  ⟨939, 33, 6, 6, 82⟩,
  ⟨939, 34, 6, 6, 82⟩,
  ⟨939, 40, 6, 6, 80⟩,
  ⟨939, 41, 6, 6, 102⟩,
  ⟨939, 42, 6, 6, 102⟩,
  ⟨939, 128, 6, 6, 50⟩,
  ⟨939, 129, 6, 6, 82⟩,
  ⟨939, 130, 6, 6, 82⟩,
  ⟨939, 136, 6, 6, 80⟩,
  ⟨939, 137, 6, 6, 102⟩,
  ⟨939, 138, 6, 6, 102⟩,
  ⟨939, 160, 4, 8, 80⟩,
  ⟨939, 161, 4, 8, 94⟩,
  ⟨939, 162, 4, 8, 94⟩,
  ⟨939, 168, 4, 8, 96⟩,
  ⟨939, 169, 4, 8, 102⟩,
  ⟨939, 170, 4, 8, 102⟩,
  ⟨939, 256, 6, 6, 50⟩,
  ⟨939, 257, 6, 6, 82⟩,
  ⟨939, 258, 6, 6, 82⟩,
  ⟨939, 264, 6, 6, 80⟩,
  ⟨939, 265, 6, 6, 102⟩,
  ⟨939, 266, 6, 6, 102⟩,
  ⟨939, 288, 4, 8, 80⟩,
  ⟨939, 289, 4, 8, 94⟩,
  ⟨939, 290, 4, 8, 94⟩,
  ⟨939, 296, 4, 8, 96⟩,
  ⟨939, 297, 4, 8, 102⟩,
  ⟨939, 298, 4, 8, 102⟩,
  ⟨939, 384, 4, 8, 80⟩,
  ⟨939, 385, 4, 8, 94⟩,
  ⟨939, 386, 4, 8, 94⟩,
  ⟨939, 392, 4, 8, 96⟩,
  ⟨939, 393, 4, 8, 102⟩,
  ⟨939, 394, 4, 8, 102⟩,
  ⟨939, 416, 4, 8, 86⟩,
  ⟨939, 417, 4, 8, 92⟩,
  ⟨939, 418, 4, 8, 92⟩,
  ⟨939, 424, 4, 8, 94⟩,
  ⟨939, 512, 6, 6, 50⟩,
  ⟨939, 513, 6, 6, 82⟩,
  ⟨939, 514, 6, 6, 82⟩,
  ⟨939, 520, 6, 6, 80⟩,
  ⟨939, 521, 6, 6, 102⟩,
  ⟨939, 522, 6, 6, 102⟩,
  ⟨939, 544, 4, 8, 80⟩,
  ⟨939, 545, 4, 8, 94⟩,
  ⟨939, 546, 4, 8, 94⟩,
  ⟨939, 552, 4, 8, 96⟩,
  ⟨939, 553, 4, 8, 102⟩,
  ⟨939, 554, 4, 8, 102⟩,
  ⟨939, 640, 4, 8, 80⟩,
  ⟨939, 641, 4, 8, 94⟩,
  ⟨939, 642, 4, 8, 94⟩,
  ⟨939, 648, 4, 8, 96⟩,
  ⟨939, 649, 4, 8, 102⟩,
  ⟨939, 650, 4, 8, 102⟩,
  ⟨939, 672, 4, 8, 86⟩,
  ⟨939, 673, 4, 8, 92⟩,
  ⟨939, 674, 4, 8, 92⟩,
  ⟨939, 680, 4, 8, 94⟩,
  ⟨939, 768, 4, 8, 80⟩,
  ⟨939, 769, 4, 8, 94⟩,
  ⟨939, 770, 4, 8, 94⟩,
  ⟨939, 776, 4, 8, 96⟩,
  ⟨939, 777, 4, 8, 102⟩,
  ⟨939, 778, 4, 8, 102⟩,
  ⟨939, 800, 4, 8, 86⟩,
  ⟨939, 801, 4, 8, 92⟩,
  ⟨939, 802, 4, 8, 92⟩,
  ⟨939, 808, 4, 8, 94⟩,
  ⟨939, 896, 4, 8, 86⟩,
  ⟨939, 897, 4, 8, 92⟩,
  ⟨939, 898, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range939J0Keys : erdos1011PriceS10A4L5Range939J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range939J0Domain 939 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range939J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range939J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range939J0 {R J : Nat}
    (hR : 939 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 904)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range939J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range939J0Keys erdos1011PriceS10A4L5Range939J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range939J0
