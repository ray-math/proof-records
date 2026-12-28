import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range339Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range339Table : List Erdos1011PriceWitness := [
  ⟨339, 1, 8, 10, 44⟩,
  ⟨339, 2, 8, 8, 46⟩,
  ⟨339, 16, 8, 6, 46⟩,
  ⟨339, 17, 8, 10, 70⟩,
  ⟨339, 18, 8, 8, 70⟩,
  ⟨339, 64, 8, 6, 44⟩,
  ⟨339, 65, 8, 8, 70⟩,
  ⟨339, 66, 8, 8, 70⟩,
  ⟨339, 80, 8, 6, 70⟩,
  ⟨339, 81, 8, 10, 80⟩,
  ⟨339, 82, 8, 8, 78⟩,
  ⟨339, 256, 8, 8, 46⟩,
  ⟨339, 258, 8, 8, 72⟩,
  ⟨339, 272, 8, 8, 70⟩,
  ⟨339, 274, 8, 8, 80⟩,
  ⟨339, 320, 8, 8, 70⟩,
  ⟨339, 322, 8, 8, 82⟩,
  ⟨339, 336, 8, 8, 80⟩,
  ⟨339, 338, 8, 10, 76⟩,
  ⟨340, 4, 8, 8, 36⟩,
  ⟨340, 16, 8, 8, 36⟩,
  ⟨340, 20, 8, 8, 54⟩,
  ⟨340, 64, 8, 8, 36⟩,
  ⟨340, 68, 8, 8, 52⟩,
  ⟨340, 80, 8, 8, 52⟩,
  ⟨340, 84, 8, 8, 56⟩,
  ⟨340, 256, 8, 8, 36⟩,
  ⟨340, 260, 6, 8, 52⟩,
  ⟨340, 272, 8, 8, 52⟩,
  ⟨340, 276, 6, 8, 52⟩,
  ⟨340, 320, 8, 8, 54⟩,
  ⟨340, 324, 6, 8, 52⟩,
  ⟨340, 336, 8, 8, 56⟩,
  ⟨340, 340, 0, 10, 40⟩,
  ⟨341, 1, 8, 8, 44⟩,
  ⟨341, 4, 8, 6, 44⟩,
  ⟨341, 5, 8, 8, 70⟩,
  ⟨341, 16, 8, 6, 44⟩,
  ⟨341, 17, 8, 8, 68⟩,
  ⟨341, 20, 8, 8, 68⟩,
  ⟨341, 21, 6, 8, 80⟩,
  ⟨341, 64, 8, 6, 44⟩,
  ⟨341, 65, 8, 8, 68⟩,
  ⟨341, 68, 8, 6, 68⟩,
  ⟨341, 69, 6, 8, 78⟩,
  ⟨341, 80, 8, 8, 68⟩,
  ⟨341, 81, 6, 8, 76⟩,
  ⟨341, 84, 8, 8, 76⟩,
  ⟨341, 85, 8, 8, 74⟩,
  ⟨341, 256, 8, 8, 44⟩,
  ⟨341, 260, 8, 8, 68⟩,
  ⟨341, 272, 8, 8, 68⟩,
  ⟨341, 276, 6, 8, 76⟩,
  ⟨341, 320, 8, 8, 70⟩,
  ⟨341, 324, 6, 8, 78⟩,
  ⟨341, 336, 6, 8, 80⟩,
  ⟨341, 340, 8, 8, 74⟩,
  ⟨342, 2, 8, 8, 44⟩,
  ⟨342, 4, 8, 8, 44⟩,
  ⟨342, 16, 8, 6, 44⟩,
  ⟨342, 18, 8, 8, 68⟩,
  ⟨342, 20, 8, 8, 70⟩,
  ⟨342, 64, 8, 6, 44⟩,
  ⟨342, 66, 8, 8, 68⟩,
  ⟨342, 68, 8, 8, 68⟩,
  ⟨342, 80, 8, 8, 68⟩,
  ⟨342, 82, 6, 8, 76⟩,
  ⟨342, 84, 6, 8, 80⟩,
  ⟨342, 256, 8, 6, 44⟩,
  ⟨342, 258, 8, 8, 70⟩,
  ⟨342, 260, 8, 8, 68⟩,
  ⟨342, 272, 8, 6, 68⟩,
  ⟨342, 274, 6, 8, 78⟩,
  ⟨342, 276, 6, 8, 78⟩,
  ⟨342, 320, 8, 8, 68⟩,
  ⟨342, 322, 6, 8, 80⟩,
  ⟨342, 324, 6, 8, 76⟩,
  ⟨342, 336, 8, 8, 76⟩,
  ⟨342, 338, 8, 8, 74⟩,
  ⟨342, 340, 8, 8, 74⟩]

theorem erdos1011PriceS10A5L9Range339Keys : erdos1011PriceS10A5L9Range339Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range339Domain 339 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range339Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range339Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range339 {R J : Nat}
    (hR : 339 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range339Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range339Keys erdos1011PriceS10A5L9Range339Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range339
