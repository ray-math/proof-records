import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range297Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range297Table : List Erdos1011PriceWitness := [
  ⟨297, 1, 8, 6, 36⟩,
  ⟨297, 8, 8, 6, 36⟩,
  ⟨297, 9, 8, 6, 52⟩,
  ⟨297, 32, 8, 6, 34⟩,
  ⟨297, 33, 8, 6, 52⟩,
  ⟨297, 40, 8, 6, 52⟩,
  ⟨297, 41, 8, 8, 52⟩,
  ⟨297, 256, 6, 10, 32⟩,
  ⟨297, 257, 6, 10, 46⟩,
  ⟨297, 264, 6, 10, 46⟩,
  ⟨297, 265, 4, 10, 46⟩,
  ⟨297, 288, 6, 8, 48⟩,
  ⟨297, 289, 6, 10, 50⟩,
  ⟨297, 296, 6, 10, 50⟩,
  ⟨297, 297, 0, 10, 40⟩,
  ⟨298, 2, 8, 6, 36⟩,
  ⟨298, 8, 8, 6, 34⟩,
  ⟨298, 10, 8, 6, 52⟩,
  ⟨298, 32, 8, 6, 36⟩,
  ⟨298, 34, 8, 6, 52⟩,
  ⟨298, 40, 8, 6, 52⟩,
  ⟨298, 42, 8, 8, 52⟩,
  ⟨298, 256, 6, 10, 32⟩,
  ⟨298, 258, 6, 10, 46⟩,
  ⟨298, 264, 6, 8, 48⟩,
  ⟨298, 266, 6, 10, 50⟩,
  ⟨298, 288, 6, 10, 46⟩,
  ⟨298, 290, 4, 10, 46⟩,
  ⟨298, 296, 6, 10, 50⟩,
  ⟨298, 298, 0, 10, 40⟩,
  ⟨299, 1, 8, 6, 42⟩,
  ⟨299, 2, 8, 6, 42⟩,
  ⟨299, 8, 8, 4, 40⟩,
  ⟨299, 9, 6, 6, 64⟩,
  ⟨299, 10, 6, 6, 66⟩,
  ⟨299, 32, 8, 4, 40⟩,
  ⟨299, 33, 6, 6, 66⟩,
  ⟨299, 34, 6, 6, 64⟩,
  ⟨299, 40, 8, 6, 62⟩,
  ⟨299, 41, 6, 6, 74⟩,
  ⟨299, 42, 6, 6, 74⟩,
  ⟨299, 256, 6, 8, 38⟩,
  ⟨299, 257, 4, 8, 58⟩,
  ⟨299, 258, 4, 8, 58⟩,
  ⟨299, 264, 6, 8, 58⟩,
  ⟨299, 265, 4, 8, 64⟩,
  ⟨299, 266, 4, 8, 66⟩,
  ⟨299, 288, 6, 8, 58⟩,
  ⟨299, 289, 4, 8, 66⟩,
  ⟨299, 290, 4, 8, 64⟩,
  ⟨299, 296, 6, 8, 66⟩,
  ⟨299, 297, 4, 8, 66⟩,
  ⟨299, 298, 4, 8, 66⟩,
  ⟨300, 4, 8, 8, 34⟩,
  ⟨300, 8, 8, 6, 34⟩,
  ⟨300, 32, 8, 6, 32⟩,
  ⟨300, 36, 8, 8, 50⟩,
  ⟨300, 40, 8, 8, 50⟩,
  ⟨300, 256, 6, 8, 34⟩,
  ⟨300, 260, 6, 10, 46⟩,
  ⟨300, 264, 6, 8, 48⟩,
  ⟨300, 288, 6, 8, 48⟩,
  ⟨300, 292, 6, 10, 50⟩,
  ⟨300, 296, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L7Range297Keys : erdos1011PriceS9A5L7Range297Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range297Domain 297 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range297Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range297Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range297 {R J : Nat}
    (hR : 297 ≤ R ∧ R < 301) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range297Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range297Keys erdos1011PriceS9A5L7Range297Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range297
