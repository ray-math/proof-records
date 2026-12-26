import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange939J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 808))
def erdos1011PriceS10A6L7EdgeRange939J0Table : List Erdos1011PriceWitness := [
  ⟨939, 1, 6, 4, 48⟩,
  ⟨939, 2, 6, 4, 48⟩,
  ⟨939, 8, 6, 2, 46⟩,
  ⟨939, 9, 6, 4, 76⟩,
  ⟨939, 10, 6, 4, 78⟩,
  ⟨939, 32, 6, 2, 46⟩,
  ⟨939, 33, 6, 4, 78⟩,
  ⟨939, 34, 6, 4, 76⟩,
  ⟨939, 40, 6, 4, 74⟩,
  ⟨939, 41, 6, 4, 96⟩,
  ⟨939, 42, 6, 4, 96⟩,
  ⟨939, 128, 6, 6, 48⟩,
  ⟨939, 129, 5, 6, 79⟩,
  ⟨939, 130, 5, 6, 79⟩,
  ⟨939, 136, 5, 6, 78⟩,
  ⟨939, 137, 4, 6, 94⟩,
  ⟨939, 138, 4, 6, 96⟩,
  ⟨939, 160, 5, 6, 78⟩,
  ⟨939, 161, 4, 6, 96⟩,
  ⟨939, 162, 4, 6, 94⟩,
  ⟨939, 168, 4, 6, 94⟩,
  ⟨939, 169, 4, 6, 104⟩,
  ⟨939, 170, 4, 6, 104⟩,
  ⟨939, 256, 6, 6, 48⟩,
  ⟨939, 257, 5, 6, 79⟩,
  ⟨939, 258, 5, 6, 79⟩,
  ⟨939, 264, 5, 6, 78⟩,
  ⟨939, 265, 4, 6, 94⟩,
  ⟨939, 266, 4, 6, 96⟩,
  ⟨939, 288, 5, 6, 78⟩,
  ⟨939, 289, 4, 6, 96⟩,
  ⟨939, 290, 4, 6, 94⟩,
  ⟨939, 296, 4, 6, 94⟩,
  ⟨939, 297, 4, 6, 104⟩,
  ⟨939, 298, 4, 6, 104⟩,
  ⟨939, 384, 4, 8, 72⟩,
  ⟨939, 385, 4, 8, 88⟩,
  ⟨939, 386, 4, 8, 88⟩,
  ⟨939, 392, 4, 8, 88⟩,
  ⟨939, 393, 4, 8, 96⟩,
  ⟨939, 394, 4, 8, 98⟩,
  ⟨939, 416, 4, 8, 88⟩,
  ⟨939, 417, 4, 8, 98⟩,
  ⟨939, 418, 4, 8, 96⟩,
  ⟨939, 424, 4, 8, 96⟩,
  ⟨939, 425, 4, 8, 100⟩,
  ⟨939, 426, 4, 8, 100⟩,
  ⟨939, 512, 6, 6, 48⟩,
  ⟨939, 513, 5, 6, 79⟩,
  ⟨939, 514, 5, 6, 79⟩,
  ⟨939, 520, 5, 6, 78⟩,
  ⟨939, 521, 4, 6, 94⟩,
  ⟨939, 522, 4, 6, 96⟩,
  ⟨939, 544, 5, 6, 78⟩,
  ⟨939, 545, 4, 6, 96⟩,
  ⟨939, 546, 4, 6, 94⟩,
  ⟨939, 552, 4, 6, 94⟩,
  ⟨939, 553, 4, 6, 104⟩,
  ⟨939, 554, 4, 6, 104⟩,
  ⟨939, 640, 4, 8, 72⟩,
  ⟨939, 641, 4, 8, 88⟩,
  ⟨939, 642, 4, 8, 88⟩,
  ⟨939, 648, 4, 8, 88⟩,
  ⟨939, 649, 4, 8, 96⟩,
  ⟨939, 650, 4, 8, 98⟩,
  ⟨939, 672, 4, 8, 88⟩,
  ⟨939, 673, 4, 8, 98⟩,
  ⟨939, 674, 4, 8, 96⟩,
  ⟨939, 680, 4, 8, 96⟩,
  ⟨939, 681, 4, 8, 100⟩,
  ⟨939, 682, 4, 8, 100⟩,
  ⟨939, 768, 4, 8, 72⟩,
  ⟨939, 769, 4, 8, 88⟩,
  ⟨939, 770, 4, 8, 88⟩,
  ⟨939, 776, 4, 8, 88⟩,
  ⟨939, 777, 4, 8, 96⟩,
  ⟨939, 778, 4, 8, 98⟩,
  ⟨939, 800, 4, 8, 88⟩,
  ⟨939, 801, 4, 8, 98⟩,
  ⟨939, 802, 4, 8, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange939J0Keys : erdos1011PriceS10A6L7EdgeRange939J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange939J0Domain 939 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange939J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange939J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange939J0 {R J : Nat}
    (hR : 939 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 808)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange939J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange939J0Keys erdos1011PriceS10A6L7EdgeRange939J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange939J0
