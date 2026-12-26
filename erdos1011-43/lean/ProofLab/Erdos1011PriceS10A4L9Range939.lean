import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range939Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range939Table : List Erdos1011PriceWitness := [
  ⟨939, 1, 6, 6, 48⟩,
  ⟨939, 2, 6, 4, 48⟩,
  ⟨939, 8, 6, 2, 46⟩,
  ⟨939, 9, 4, 6, 78⟩,
  ⟨939, 10, 6, 4, 78⟩,
  ⟨939, 32, 6, 2, 46⟩,
  ⟨939, 33, 4, 6, 78⟩,
  ⟨939, 34, 6, 4, 76⟩,
  ⟨939, 40, 6, 4, 74⟩,
  ⟨939, 41, 4, 6, 92⟩,
  ⟨939, 42, 6, 4, 96⟩,
  ⟨939, 128, 6, 4, 48⟩,
  ⟨939, 129, 4, 6, 78⟩,
  ⟨939, 130, 6, 6, 78⟩,
  ⟨939, 136, 6, 4, 76⟩,
  ⟨939, 137, 4, 6, 92⟩,
  ⟨939, 138, 4, 6, 96⟩,
  ⟨939, 160, 6, 4, 78⟩,
  ⟨939, 161, 4, 6, 94⟩,
  ⟨939, 162, 4, 6, 96⟩,
  ⟨939, 168, 6, 4, 96⟩,
  ⟨939, 169, 4, 6, 102⟩,
  ⟨939, 170, 4, 6, 104⟩,
  ⟨939, 256, 6, 6, 48⟩,
  ⟨939, 258, 4, 6, 78⟩,
  ⟨939, 264, 4, 6, 78⟩,
  ⟨939, 266, 4, 6, 94⟩,
  ⟨939, 288, 4, 6, 78⟩,
  ⟨939, 290, 4, 6, 92⟩,
  ⟨939, 296, 4, 6, 92⟩,
  ⟨939, 298, 4, 6, 102⟩,
  ⟨939, 512, 6, 6, 48⟩,
  ⟨939, 513, 4, 8, 70⟩,
  ⟨939, 514, 4, 6, 78⟩,
  ⟨939, 520, 4, 6, 78⟩,
  ⟨939, 521, 4, 8, 86⟩,
  ⟨939, 522, 4, 6, 94⟩,
  ⟨939, 544, 4, 6, 78⟩,
  ⟨939, 545, 4, 8, 86⟩,
  ⟨939, 546, 4, 6, 92⟩,
  ⟨939, 552, 4, 6, 92⟩,
  ⟨939, 553, 4, 8, 94⟩,
  ⟨939, 554, 4, 6, 102⟩,
  ⟨939, 640, 4, 6, 78⟩,
  ⟨939, 641, 4, 8, 84⟩,
  ⟨939, 642, 4, 8, 92⟩,
  ⟨939, 648, 4, 6, 92⟩,
  ⟨939, 649, 4, 8, 92⟩,
  ⟨939, 650, 4, 8, 100⟩,
  ⟨939, 672, 4, 6, 94⟩,
  ⟨939, 673, 4, 8, 92⟩,
  ⟨939, 674, 4, 8, 100⟩,
  ⟨939, 680, 4, 6, 102⟩,
  ⟨939, 768, 4, 8, 70⟩,
  ⟨939, 770, 4, 8, 84⟩,
  ⟨939, 776, 4, 8, 86⟩,
  ⟨939, 778, 4, 8, 92⟩,
  ⟨939, 800, 4, 8, 86⟩,
  ⟨939, 802, 4, 8, 92⟩,
  ⟨939, 808, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L9Range939Keys : erdos1011PriceS10A4L9Range939Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range939Domain 939 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range939Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range939Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range939 {R J : Nat}
    (hR : 939 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range939Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range939Keys erdos1011PriceS10A4L9Range939Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range939
