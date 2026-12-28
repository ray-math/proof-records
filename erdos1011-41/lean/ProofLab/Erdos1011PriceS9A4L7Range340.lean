import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range340Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range340Table : List Erdos1011PriceWitness := [
  ⟨340, 4, 8, 6, 32⟩,
  ⟨340, 16, 8, 6, 30⟩,
  ⟨340, 20, 8, 6, 48⟩,
  ⟨340, 64, 8, 6, 32⟩,
  ⟨340, 68, 8, 6, 48⟩,
  ⟨340, 80, 8, 6, 48⟩,
  ⟨340, 84, 8, 8, 48⟩,
  ⟨340, 256, 6, 8, 30⟩,
  ⟨340, 260, 6, 8, 42⟩,
  ⟨340, 272, 6, 8, 44⟩,
  ⟨340, 276, 6, 8, 44⟩,
  ⟨340, 320, 6, 8, 42⟩,
  ⟨340, 324, 4, 8, 40⟩,
  ⟨340, 336, 6, 8, 44⟩,
  ⟨340, 340, 0, 8, 32⟩,
  ⟨341, 1, 8, 6, 40⟩,
  ⟨341, 4, 8, 4, 38⟩,
  ⟨341, 5, 6, 6, 62⟩,
  ⟨341, 16, 8, 4, 38⟩,
  ⟨341, 17, 6, 6, 60⟩,
  ⟨341, 20, 6, 6, 60⟩,
  ⟨341, 21, 6, 6, 70⟩,
  ⟨341, 64, 8, 6, 40⟩,
  ⟨341, 68, 6, 6, 60⟩,
  ⟨341, 80, 6, 6, 62⟩,
  ⟨341, 84, 6, 6, 70⟩,
  ⟨341, 256, 6, 8, 36⟩,
  ⟨341, 257, 4, 8, 54⟩,
  ⟨341, 260, 6, 8, 56⟩,
  ⟨341, 261, 4, 8, 60⟩,
  ⟨341, 272, 6, 8, 56⟩,
  ⟨341, 273, 4, 8, 60⟩,
  ⟨341, 276, 6, 8, 64⟩,
  ⟨341, 277, 4, 8, 58⟩,
  ⟨341, 320, 4, 8, 54⟩,
  ⟨341, 324, 4, 8, 60⟩,
  ⟨341, 336, 4, 8, 60⟩,
  ⟨341, 340, 4, 8, 58⟩,
  ⟨342, 2, 8, 6, 40⟩,
  ⟨342, 4, 8, 6, 40⟩,
  ⟨342, 16, 8, 4, 38⟩,
  ⟨342, 18, 6, 6, 60⟩,
  ⟨342, 20, 6, 6, 62⟩,
  ⟨342, 64, 8, 4, 38⟩,
  ⟨342, 66, 6, 6, 62⟩,
  ⟨342, 68, 6, 6, 60⟩,
  ⟨342, 80, 6, 6, 60⟩,
  ⟨342, 82, 6, 6, 70⟩,
  ⟨342, 84, 6, 6, 70⟩,
  ⟨342, 256, 6, 8, 36⟩,
  ⟨342, 258, 4, 8, 54⟩,
  ⟨342, 260, 4, 8, 54⟩,
  ⟨342, 272, 6, 8, 56⟩,
  ⟨342, 274, 4, 8, 60⟩,
  ⟨342, 276, 4, 8, 60⟩,
  ⟨342, 320, 6, 8, 56⟩,
  ⟨342, 322, 4, 8, 60⟩,
  ⟨342, 324, 4, 8, 60⟩,
  ⟨342, 336, 6, 8, 64⟩,
  ⟨342, 338, 4, 8, 58⟩,
  ⟨342, 340, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L7Range340Keys : erdos1011PriceS9A4L7Range340Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range340Domain 340 3 := by decide +kernel

theorem erdos1011PriceS9A4L7Range340Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range340Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range340 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range340Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range340Keys erdos1011PriceS9A4L7Range340Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range340
