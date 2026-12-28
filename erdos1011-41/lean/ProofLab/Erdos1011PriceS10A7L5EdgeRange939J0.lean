import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange939J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 808))
def erdos1011PriceS10A7L5EdgeRange939J0Table : List Erdos1011PriceWitness := [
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
  ⟨939, 160, 5, 8, 82⟩,
  ⟨939, 161, 4, 8, 100⟩,
  ⟨939, 162, 4, 8, 100⟩,
  ⟨939, 168, 4, 8, 100⟩,
  ⟨939, 169, 4, 8, 110⟩,
  ⟨939, 170, 4, 8, 110⟩,
  ⟨939, 256, 6, 6, 50⟩,
  ⟨939, 257, 6, 6, 82⟩,
  ⟨939, 258, 6, 6, 82⟩,
  ⟨939, 264, 6, 6, 80⟩,
  ⟨939, 265, 6, 6, 102⟩,
  ⟨939, 266, 6, 6, 102⟩,
  ⟨939, 288, 5, 8, 82⟩,
  ⟨939, 289, 4, 8, 100⟩,
  ⟨939, 290, 4, 8, 100⟩,
  ⟨939, 296, 4, 8, 100⟩,
  ⟨939, 297, 4, 8, 110⟩,
  ⟨939, 298, 4, 8, 110⟩,
  ⟨939, 384, 5, 8, 82⟩,
  ⟨939, 385, 4, 8, 100⟩,
  ⟨939, 386, 4, 8, 100⟩,
  ⟨939, 392, 4, 8, 100⟩,
  ⟨939, 393, 4, 8, 110⟩,
  ⟨939, 394, 4, 8, 110⟩,
  ⟨939, 416, 4, 10, 94⟩,
  ⟨939, 417, 4, 10, 104⟩,
  ⟨939, 418, 4, 10, 104⟩,
  ⟨939, 424, 4, 10, 104⟩,
  ⟨939, 425, 4, 10, 108⟩,
  ⟨939, 426, 4, 10, 108⟩,
  ⟨939, 512, 6, 6, 50⟩,
  ⟨939, 513, 6, 6, 82⟩,
  ⟨939, 514, 6, 6, 82⟩,
  ⟨939, 520, 6, 6, 80⟩,
  ⟨939, 521, 6, 6, 102⟩,
  ⟨939, 522, 6, 6, 102⟩,
  ⟨939, 544, 5, 8, 82⟩,
  ⟨939, 545, 4, 8, 100⟩,
  ⟨939, 546, 4, 8, 100⟩,
  ⟨939, 552, 4, 8, 100⟩,
  ⟨939, 553, 4, 8, 110⟩,
  ⟨939, 554, 4, 8, 110⟩,
  ⟨939, 640, 5, 8, 82⟩,
  ⟨939, 641, 4, 8, 100⟩,
  ⟨939, 642, 4, 8, 100⟩,
  ⟨939, 648, 4, 8, 100⟩,
  ⟨939, 649, 4, 8, 110⟩,
  ⟨939, 650, 4, 8, 110⟩,
  ⟨939, 672, 4, 10, 94⟩,
  ⟨939, 673, 4, 10, 104⟩,
  ⟨939, 674, 4, 10, 104⟩,
  ⟨939, 680, 4, 10, 104⟩,
  ⟨939, 681, 4, 10, 108⟩,
  ⟨939, 682, 4, 10, 108⟩,
  ⟨939, 768, 5, 8, 82⟩,
  ⟨939, 769, 4, 8, 100⟩,
  ⟨939, 770, 4, 8, 100⟩,
  ⟨939, 776, 4, 8, 100⟩,
  ⟨939, 777, 4, 8, 110⟩,
  ⟨939, 778, 4, 8, 110⟩,
  ⟨939, 800, 4, 10, 94⟩,
  ⟨939, 801, 4, 10, 104⟩,
  ⟨939, 802, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange939J0Keys : erdos1011PriceS10A7L5EdgeRange939J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange939J0Domain 939 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange939J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange939J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange939J0 {R J : Nat}
    (hR : 939 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 808)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange939J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange939J0Keys erdos1011PriceS10A7L5EdgeRange939J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange939J0
