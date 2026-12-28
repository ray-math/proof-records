import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range339Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range339Table : List Erdos1011PriceWitness := [
  ⟨339, 1, 8, 8, 40⟩,
  ⟨339, 2, 8, 8, 40⟩,
  ⟨339, 16, 8, 6, 40⟩,
  ⟨339, 17, 6, 8, 64⟩,
  ⟨339, 18, 8, 8, 64⟩,
  ⟨339, 64, 8, 6, 38⟩,
  ⟨339, 65, 8, 8, 64⟩,
  ⟨339, 66, 8, 8, 64⟩,
  ⟨339, 80, 8, 6, 64⟩,
  ⟨339, 81, 6, 8, 72⟩,
  ⟨339, 82, 8, 8, 72⟩,
  ⟨339, 256, 8, 8, 40⟩,
  ⟨339, 258, 8, 8, 64⟩,
  ⟨339, 272, 8, 8, 64⟩,
  ⟨339, 274, 8, 8, 72⟩,
  ⟨339, 320, 8, 8, 64⟩,
  ⟨339, 322, 8, 8, 72⟩,
  ⟨339, 336, 8, 8, 72⟩,
  ⟨339, 338, 8, 8, 64⟩,
  ⟨340, 4, 8, 8, 32⟩,
  ⟨340, 16, 8, 8, 32⟩,
  ⟨340, 20, 8, 8, 48⟩,
  ⟨340, 64, 8, 8, 32⟩,
  ⟨340, 68, 8, 8, 48⟩,
  ⟨340, 80, 8, 8, 48⟩,
  ⟨340, 84, 8, 8, 48⟩,
  ⟨340, 256, 8, 8, 32⟩,
  ⟨340, 260, 6, 8, 48⟩,
  ⟨340, 272, 8, 8, 48⟩,
  ⟨340, 276, 6, 8, 46⟩,
  ⟨340, 320, 8, 8, 48⟩,
  ⟨340, 324, 6, 8, 46⟩,
  ⟨340, 336, 8, 8, 48⟩,
  ⟨340, 340, 0, 8, 32⟩,
  ⟨341, 1, 8, 8, 40⟩,
  ⟨341, 4, 8, 6, 40⟩,
  ⟨341, 5, 6, 8, 64⟩,
  ⟨341, 16, 8, 6, 40⟩,
  ⟨341, 17, 6, 8, 64⟩,
  ⟨341, 20, 8, 8, 64⟩,
  ⟨341, 21, 6, 8, 70⟩,
  ⟨341, 64, 8, 6, 40⟩,
  ⟨341, 65, 6, 8, 64⟩,
  ⟨341, 68, 8, 6, 64⟩,
  ⟨341, 69, 6, 8, 70⟩,
  ⟨341, 80, 8, 8, 64⟩,
  ⟨341, 81, 6, 8, 70⟩,
  ⟨341, 84, 8, 8, 72⟩,
  ⟨341, 85, 6, 8, 64⟩,
  ⟨341, 256, 8, 8, 40⟩,
  ⟨341, 260, 6, 8, 64⟩,
  ⟨341, 272, 6, 8, 64⟩,
  ⟨341, 276, 6, 8, 70⟩,
  ⟨341, 320, 6, 8, 64⟩,
  ⟨341, 324, 6, 8, 70⟩,
  ⟨341, 336, 6, 8, 70⟩,
  ⟨341, 340, 6, 8, 64⟩,
  ⟨342, 2, 8, 8, 40⟩,
  ⟨342, 4, 8, 8, 40⟩,
  ⟨342, 16, 8, 6, 40⟩,
  ⟨342, 18, 6, 8, 64⟩,
  ⟨342, 20, 6, 8, 64⟩,
  ⟨342, 64, 8, 6, 40⟩,
  ⟨342, 66, 6, 8, 64⟩,
  ⟨342, 68, 6, 8, 64⟩,
  ⟨342, 80, 8, 8, 64⟩,
  ⟨342, 82, 6, 8, 70⟩,
  ⟨342, 84, 6, 8, 70⟩,
  ⟨342, 256, 8, 6, 40⟩,
  ⟨342, 258, 6, 8, 64⟩,
  ⟨342, 260, 6, 8, 64⟩,
  ⟨342, 272, 8, 6, 64⟩,
  ⟨342, 274, 6, 8, 70⟩,
  ⟨342, 276, 6, 8, 70⟩,
  ⟨342, 320, 8, 8, 64⟩,
  ⟨342, 322, 6, 8, 70⟩,
  ⟨342, 324, 6, 8, 70⟩,
  ⟨342, 336, 8, 8, 72⟩,
  ⟨342, 338, 6, 8, 64⟩,
  ⟨342, 340, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L9Range339Keys : erdos1011PriceS10A4L9Range339Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range339Domain 339 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range339Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range339Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range339 {R J : Nat}
    (hR : 339 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range339Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range339Keys erdos1011PriceS10A4L9Range339Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range339
