import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range335Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range335Table : List Erdos1011PriceWitness := [
  ⟨335, 1, 6, 6, 36⟩,
  ⟨335, 2, 6, 6, 36⟩,
  ⟨335, 4, 6, 6, 36⟩,
  ⟨335, 5, 4, 6, 60⟩,
  ⟨335, 8, 6, 4, 36⟩,
  ⟨335, 9, 4, 6, 60⟩,
  ⟨335, 10, 4, 6, 60⟩,
  ⟨335, 64, 6, 4, 36⟩,
  ⟨335, 66, 4, 6, 60⟩,
  ⟨335, 68, 4, 6, 60⟩,
  ⟨335, 72, 4, 6, 60⟩,
  ⟨335, 74, 4, 6, 72⟩,
  ⟨335, 256, 6, 6, 36⟩,
  ⟨335, 257, 4, 6, 60⟩,
  ⟨335, 258, 4, 6, 60⟩,
  ⟨335, 260, 4, 6, 60⟩,
  ⟨335, 261, 4, 8, 72⟩,
  ⟨335, 264, 4, 6, 60⟩,
  ⟨335, 265, 4, 8, 72⟩,
  ⟨335, 266, 4, 8, 72⟩,
  ⟨335, 320, 4, 6, 60⟩,
  ⟨335, 322, 4, 8, 72⟩,
  ⟨335, 324, 4, 8, 72⟩,
  ⟨335, 328, 4, 6, 72⟩,
  ⟨335, 330, 4, 8, 78⟩,
  ⟨336, 16, 10, 6, 28⟩,
  ⟨336, 64, 10, 6, 28⟩,
  ⟨336, 80, 10, 8, 36⟩,
  ⟨336, 256, 6, 10, 26⟩,
  ⟨336, 272, 6, 10, 34⟩,
  ⟨336, 320, 6, 10, 34⟩,
  ⟨336, 336, 0, 10, 30⟩,
  ⟨337, 1, 8, 8, 34⟩,
  ⟨337, 16, 8, 6, 32⟩,
  ⟨337, 17, 8, 8, 50⟩,
  ⟨337, 64, 8, 6, 34⟩,
  ⟨337, 80, 8, 8, 50⟩,
  ⟨337, 256, 6, 8, 34⟩,
  ⟨337, 257, 6, 10, 46⟩,
  ⟨337, 272, 6, 8, 48⟩,
  ⟨337, 273, 6, 10, 50⟩,
  ⟨337, 320, 6, 8, 48⟩,
  ⟨337, 336, 6, 10, 52⟩,
  ⟨338, 2, 8, 6, 36⟩,
  ⟨338, 16, 8, 6, 36⟩,
  ⟨338, 18, 8, 6, 52⟩,
  ⟨338, 64, 8, 6, 34⟩,
  ⟨338, 66, 8, 6, 52⟩,
  ⟨338, 80, 8, 6, 52⟩,
  ⟨338, 82, 8, 8, 52⟩,
  ⟨338, 256, 6, 10, 32⟩,
  ⟨338, 258, 6, 10, 46⟩,
  ⟨338, 272, 6, 10, 46⟩,
  ⟨338, 274, 4, 10, 46⟩,
  ⟨338, 320, 6, 8, 48⟩,
  ⟨338, 322, 6, 10, 50⟩,
  ⟨338, 336, 6, 10, 50⟩,
  ⟨338, 338, 0, 10, 40⟩,
  ⟨339, 1, 6, 8, 38⟩,
  ⟨339, 2, 6, 6, 40⟩,
  ⟨339, 16, 8, 4, 38⟩,
  ⟨339, 17, 6, 8, 58⟩,
  ⟨339, 18, 6, 6, 58⟩,
  ⟨339, 64, 8, 6, 38⟩,
  ⟨339, 66, 6, 6, 60⟩,
  ⟨339, 80, 6, 6, 60⟩,
  ⟨339, 82, 6, 8, 68⟩,
  ⟨339, 256, 6, 8, 38⟩,
  ⟨339, 257, 6, 8, 58⟩,
  ⟨339, 258, 6, 8, 58⟩,
  ⟨339, 272, 6, 8, 58⟩,
  ⟨339, 273, 4, 8, 68⟩,
  ⟨339, 274, 6, 8, 66⟩,
  ⟨339, 320, 6, 8, 58⟩,
  ⟨339, 322, 6, 8, 68⟩,
  ⟨339, 336, 6, 8, 68⟩,
  ⟨339, 338, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range335Keys : erdos1011PriceS9A5L7Range335Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range335Domain 335 5 := by decide +kernel

theorem erdos1011PriceS9A5L7Range335Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range335Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range335 {R J : Nat}
    (hR : 335 ≤ R ∧ R < 340) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range335Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range335Keys erdos1011PriceS9A5L7Range335Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range335
