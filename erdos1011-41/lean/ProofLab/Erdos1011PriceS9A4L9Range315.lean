import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range315Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range315Table : List Erdos1011PriceWitness := [
  ⟨315, 1, 4, 6, 34⟩,
  ⟨315, 2, 6, 4, 34⟩,
  ⟨315, 8, 6, 4, 34⟩,
  ⟨315, 9, 4, 6, 52⟩,
  ⟨315, 10, 4, 4, 56⟩,
  ⟨315, 16, 4, 6, 34⟩,
  ⟨315, 17, 4, 6, 52⟩,
  ⟨315, 18, 4, 6, 52⟩,
  ⟨315, 32, 4, 4, 36⟩,
  ⟨315, 33, 4, 6, 52⟩,
  ⟨315, 34, 4, 4, 54⟩,
  ⟨315, 40, 4, 4, 54⟩,
  ⟨315, 41, 4, 6, 64⟩,
  ⟨315, 42, 4, 6, 66⟩,
  ⟨315, 256, 4, 4, 36⟩,
  ⟨315, 258, 4, 4, 54⟩,
  ⟨315, 264, 4, 4, 54⟩,
  ⟨315, 266, 4, 6, 66⟩,
  ⟨315, 272, 4, 6, 52⟩,
  ⟨315, 274, 4, 6, 64⟩,
  ⟨315, 288, 4, 6, 52⟩,
  ⟨315, 290, 4, 6, 62⟩,
  ⟨315, 296, 4, 6, 62⟩,
  ⟨315, 298, 4, 6, 70⟩,
  ⟨316, 4, 6, 6, 30⟩,
  ⟨316, 8, 6, 6, 30⟩,
  ⟨316, 16, 6, 6, 30⟩,
  ⟨316, 20, 6, 6, 52⟩,
  ⟨316, 32, 6, 6, 30⟩,
  ⟨316, 36, 6, 6, 50⟩,
  ⟨316, 40, 6, 6, 52⟩,
  ⟨316, 256, 6, 4, 30⟩,
  ⟨316, 260, 6, 6, 48⟩,
  ⟨316, 264, 6, 6, 50⟩,
  ⟨316, 272, 6, 6, 50⟩,
  ⟨316, 276, 4, 8, 60⟩,
  ⟨316, 288, 6, 6, 48⟩,
  ⟨316, 292, 6, 6, 56⟩,
  ⟨316, 296, 4, 8, 60⟩,
  ⟨317, 1, 6, 4, 34⟩,
  ⟨317, 4, 6, 4, 34⟩,
  ⟨317, 5, 4, 4, 56⟩,
  ⟨317, 8, 4, 6, 34⟩,
  ⟨317, 9, 4, 6, 52⟩,
  ⟨317, 16, 4, 6, 34⟩,
  ⟨317, 17, 4, 6, 52⟩,
  ⟨317, 20, 4, 6, 52⟩,
  ⟨317, 21, 4, 6, 66⟩,
  ⟨317, 32, 4, 4, 36⟩,
  ⟨317, 33, 4, 4, 54⟩,
  ⟨317, 36, 4, 4, 54⟩,
  ⟨317, 37, 4, 6, 66⟩,
  ⟨317, 40, 4, 6, 52⟩,
  ⟨317, 41, 4, 6, 64⟩,
  ⟨317, 256, 4, 4, 36⟩,
  ⟨317, 260, 4, 4, 54⟩,
  ⟨317, 264, 4, 6, 52⟩,
  ⟨317, 272, 4, 6, 52⟩,
  ⟨317, 276, 4, 6, 64⟩,
  ⟨317, 288, 4, 6, 52⟩,
  ⟨317, 292, 4, 6, 62⟩,
  ⟨317, 296, 3, 6, 64⟩]

theorem erdos1011PriceS9A4L9Range315Keys : erdos1011PriceS9A4L9Range315Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range315Domain 315 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range315Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range315Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range315 {R J : Nat}
    (hR : 315 ≤ R ∧ R < 318) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range315Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range315Keys erdos1011PriceS9A4L9Range315Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range315
