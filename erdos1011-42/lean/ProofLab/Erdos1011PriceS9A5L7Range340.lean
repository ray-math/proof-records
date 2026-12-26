import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range340Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range340Table : List Erdos1011PriceWitness := [
  ⟨340, 4, 8, 6, 36⟩,
  ⟨340, 16, 8, 6, 34⟩,
  ⟨340, 20, 8, 6, 52⟩,
  ⟨340, 64, 8, 6, 36⟩,
  ⟨340, 68, 8, 6, 52⟩,
  ⟨340, 80, 8, 6, 52⟩,
  ⟨340, 84, 8, 8, 52⟩,
  ⟨340, 256, 6, 10, 32⟩,
  ⟨340, 260, 6, 10, 46⟩,
  ⟨340, 272, 6, 8, 48⟩,
  ⟨340, 276, 6, 10, 50⟩,
  ⟨340, 320, 6, 10, 46⟩,
  ⟨340, 324, 4, 10, 46⟩,
  ⟨340, 336, 6, 10, 50⟩,
  ⟨340, 340, 0, 10, 40⟩,
  ⟨341, 1, 8, 6, 42⟩,
  ⟨341, 4, 8, 4, 40⟩,
  ⟨341, 5, 6, 6, 66⟩,
  ⟨341, 16, 8, 4, 40⟩,
  ⟨341, 17, 6, 6, 64⟩,
  ⟨341, 20, 8, 6, 62⟩,
  ⟨341, 21, 6, 6, 74⟩,
  ⟨341, 64, 8, 6, 42⟩,
  ⟨341, 68, 6, 6, 64⟩,
  ⟨341, 80, 6, 6, 66⟩,
  ⟨341, 84, 6, 6, 74⟩,
  ⟨341, 256, 6, 8, 38⟩,
  ⟨341, 257, 4, 8, 58⟩,
  ⟨341, 260, 6, 8, 58⟩,
  ⟨341, 261, 4, 8, 66⟩,
  ⟨341, 272, 6, 8, 58⟩,
  ⟨341, 273, 4, 8, 64⟩,
  ⟨341, 276, 6, 8, 66⟩,
  ⟨341, 277, 4, 8, 66⟩,
  ⟨341, 320, 4, 8, 58⟩,
  ⟨341, 324, 4, 8, 64⟩,
  ⟨341, 336, 4, 8, 66⟩,
  ⟨341, 340, 4, 8, 66⟩,
  ⟨342, 2, 8, 6, 42⟩,
  ⟨342, 4, 8, 6, 42⟩,
  ⟨342, 16, 8, 4, 40⟩,
  ⟨342, 18, 6, 6, 64⟩,
  ⟨342, 20, 6, 6, 66⟩,
  ⟨342, 64, 8, 4, 40⟩,
  ⟨342, 66, 6, 6, 66⟩,
  ⟨342, 68, 6, 6, 64⟩,
  ⟨342, 80, 8, 6, 62⟩,
  ⟨342, 82, 6, 6, 74⟩,
  ⟨342, 84, 6, 6, 74⟩,
  ⟨342, 256, 6, 8, 38⟩,
  ⟨342, 258, 4, 8, 58⟩,
  ⟨342, 260, 4, 8, 58⟩,
  ⟨342, 272, 6, 8, 58⟩,
  ⟨342, 274, 4, 8, 64⟩,
  ⟨342, 276, 4, 8, 66⟩,
  ⟨342, 320, 6, 8, 58⟩,
  ⟨342, 322, 4, 8, 66⟩,
  ⟨342, 324, 4, 8, 64⟩,
  ⟨342, 336, 6, 8, 66⟩,
  ⟨342, 338, 4, 8, 66⟩,
  ⟨342, 340, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range340Keys : erdos1011PriceS9A5L7Range340Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range340Domain 340 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range340Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range340Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range340 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range340Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range340Keys erdos1011PriceS9A5L7Range340Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range340
