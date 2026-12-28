import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range339Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range339Table : List Erdos1011PriceWitness := [
  ⟨339, 1, 6, 8, 34⟩,
  ⟨339, 2, 6, 6, 36⟩,
  ⟨339, 16, 6, 4, 36⟩,
  ⟨339, 17, 4, 8, 54⟩,
  ⟨339, 18, 6, 6, 54⟩,
  ⟨339, 64, 6, 4, 34⟩,
  ⟨339, 65, 6, 6, 54⟩,
  ⟨339, 66, 6, 6, 54⟩,
  ⟨339, 80, 6, 4, 54⟩,
  ⟨339, 81, 4, 8, 62⟩,
  ⟨339, 82, 6, 6, 60⟩,
  ⟨339, 256, 6, 6, 36⟩,
  ⟨339, 258, 6, 6, 56⟩,
  ⟨339, 272, 6, 6, 54⟩,
  ⟨339, 274, 6, 6, 62⟩,
  ⟨339, 320, 6, 6, 54⟩,
  ⟨339, 322, 6, 6, 64⟩,
  ⟨339, 336, 6, 6, 62⟩,
  ⟨339, 338, 6, 8, 60⟩,
  ⟨340, 4, 6, 6, 28⟩,
  ⟨340, 16, 6, 6, 28⟩,
  ⟨340, 20, 6, 6, 42⟩,
  ⟨340, 64, 6, 6, 28⟩,
  ⟨340, 68, 6, 6, 40⟩,
  ⟨340, 80, 6, 6, 40⟩,
  ⟨340, 84, 6, 6, 44⟩,
  ⟨340, 256, 6, 6, 28⟩,
  ⟨340, 260, 4, 6, 40⟩,
  ⟨340, 272, 6, 6, 40⟩,
  ⟨340, 276, 4, 6, 40⟩,
  ⟨340, 320, 6, 6, 42⟩,
  ⟨340, 324, 4, 6, 40⟩,
  ⟨340, 336, 6, 6, 44⟩,
  ⟨340, 340, 0, 8, 32⟩,
  ⟨341, 1, 6, 6, 34⟩,
  ⟨341, 4, 6, 4, 34⟩,
  ⟨341, 5, 4, 6, 54⟩,
  ⟨341, 16, 6, 4, 34⟩,
  ⟨341, 17, 4, 6, 52⟩,
  ⟨341, 20, 6, 6, 52⟩,
  ⟨341, 21, 4, 6, 60⟩,
  ⟨341, 64, 6, 4, 34⟩,
  ⟨341, 65, 4, 6, 52⟩,
  ⟨341, 68, 6, 4, 52⟩,
  ⟨341, 69, 4, 6, 58⟩,
  ⟨341, 80, 6, 6, 52⟩,
  ⟨341, 81, 4, 6, 56⟩,
  ⟨341, 84, 6, 6, 58⟩,
  ⟨341, 85, 4, 6, 58⟩,
  ⟨341, 256, 6, 6, 34⟩,
  ⟨341, 260, 4, 6, 52⟩,
  ⟨341, 272, 4, 6, 52⟩,
  ⟨341, 276, 4, 6, 56⟩,
  ⟨341, 320, 4, 6, 54⟩,
  ⟨341, 324, 4, 6, 58⟩,
  ⟨341, 336, 4, 6, 60⟩,
  ⟨341, 340, 4, 6, 58⟩,
  ⟨342, 2, 6, 6, 34⟩,
  ⟨342, 4, 6, 6, 34⟩,
  ⟨342, 16, 6, 4, 34⟩,
  ⟨342, 18, 4, 6, 52⟩,
  ⟨342, 20, 4, 6, 54⟩,
  ⟨342, 64, 6, 4, 34⟩,
  ⟨342, 66, 4, 6, 52⟩,
  ⟨342, 68, 4, 6, 52⟩,
  ⟨342, 80, 6, 6, 52⟩,
  ⟨342, 82, 4, 6, 56⟩,
  ⟨342, 84, 4, 6, 60⟩,
  ⟨342, 256, 6, 4, 34⟩,
  ⟨342, 258, 4, 6, 54⟩,
  ⟨342, 260, 4, 6, 52⟩,
  ⟨342, 272, 6, 4, 52⟩,
  ⟨342, 274, 4, 6, 58⟩,
  ⟨342, 276, 4, 6, 58⟩,
  ⟨342, 320, 6, 6, 52⟩,
  ⟨342, 322, 4, 6, 60⟩,
  ⟨342, 324, 4, 6, 56⟩,
  ⟨342, 336, 6, 6, 58⟩,
  ⟨342, 338, 4, 6, 58⟩,
  ⟨342, 340, 4, 6, 58⟩]

theorem erdos1011PriceS9A4L9Range339Keys : erdos1011PriceS9A4L9Range339Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range339Domain 339 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range339Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range339Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range339 {R J : Nat}
    (hR : 339 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range339Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range339Keys erdos1011PriceS9A4L9Range339Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range339
