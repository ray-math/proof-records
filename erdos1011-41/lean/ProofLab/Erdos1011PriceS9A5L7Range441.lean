import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range441Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range441Table : List Erdos1011PriceWitness := [
  ⟨441, 1, 6, 2, 34⟩,
  ⟨441, 8, 6, 4, 36⟩,
  ⟨441, 9, 4, 4, 54⟩,
  ⟨441, 16, 4, 6, 36⟩,
  ⟨441, 17, 4, 6, 54⟩,
  ⟨441, 32, 6, 4, 34⟩,
  ⟨441, 33, 4, 4, 56⟩,
  ⟨441, 40, 4, 4, 56⟩,
  ⟨441, 41, 4, 6, 66⟩,
  ⟨441, 128, 4, 6, 36⟩,
  ⟨441, 129, 4, 6, 54⟩,
  ⟨441, 136, 4, 6, 54⟩,
  ⟨441, 137, 4, 6, 64⟩,
  ⟨441, 144, 4, 6, 54⟩,
  ⟨441, 145, 4, 6, 66⟩,
  ⟨441, 160, 4, 6, 54⟩,
  ⟨441, 161, 4, 6, 66⟩,
  ⟨441, 168, 4, 6, 66⟩,
  ⟨441, 169, 4, 6, 72⟩,
  ⟨441, 256, 4, 6, 36⟩,
  ⟨441, 257, 4, 6, 54⟩,
  ⟨441, 264, 4, 6, 54⟩,
  ⟨441, 265, 4, 6, 64⟩,
  ⟨441, 272, 4, 6, 54⟩,
  ⟨441, 273, 4, 6, 66⟩,
  ⟨441, 288, 4, 6, 54⟩,
  ⟨441, 289, 4, 6, 66⟩,
  ⟨441, 296, 4, 6, 66⟩,
  ⟨441, 297, 4, 6, 72⟩,
  ⟨441, 384, 4, 6, 54⟩,
  ⟨441, 385, 4, 6, 66⟩,
  ⟨441, 392, 3, 8, 65⟩,
  ⟨441, 393, 2, 8, 68⟩,
  ⟨441, 400, 3, 8, 63⟩,
  ⟨441, 401, 2, 8, 68⟩,
  ⟨441, 416, 3, 8, 66⟩,
  ⟨441, 417, 2, 8, 72⟩,
  ⟨441, 424, 2, 8, 70⟩,
  ⟨441, 425, 2, 8, 72⟩,
  ⟨442, 2, 6, 2, 34⟩,
  ⟨442, 8, 6, 4, 34⟩,
  ⟨442, 10, 4, 4, 56⟩,
  ⟨442, 16, 4, 6, 36⟩,
  ⟨442, 18, 4, 6, 54⟩,
  ⟨442, 32, 6, 4, 36⟩,
  ⟨442, 34, 4, 4, 54⟩,
  ⟨442, 40, 4, 4, 56⟩,
  ⟨442, 42, 4, 6, 66⟩,
  ⟨442, 128, 4, 6, 36⟩,
  ⟨442, 130, 4, 6, 54⟩,
  ⟨442, 136, 4, 6, 54⟩,
  ⟨442, 138, 4, 6, 66⟩,
  ⟨442, 144, 4, 6, 54⟩,
  ⟨442, 146, 4, 6, 66⟩,
  ⟨442, 160, 4, 6, 54⟩,
  ⟨442, 162, 4, 6, 64⟩,
  ⟨442, 168, 4, 6, 66⟩,
  ⟨442, 170, 4, 6, 72⟩,
  ⟨442, 256, 4, 6, 36⟩,
  ⟨442, 258, 4, 6, 54⟩,
  ⟨442, 264, 4, 6, 54⟩,
  ⟨442, 266, 4, 6, 66⟩,
  ⟨442, 272, 4, 6, 54⟩,
  ⟨442, 274, 4, 6, 66⟩,
  ⟨442, 288, 4, 6, 54⟩,
  ⟨442, 290, 4, 6, 64⟩,
  ⟨442, 296, 4, 6, 66⟩,
  ⟨442, 298, 4, 6, 72⟩,
  ⟨442, 384, 4, 6, 54⟩,
  ⟨442, 386, 4, 6, 66⟩,
  ⟨442, 392, 3, 8, 66⟩,
  ⟨442, 394, 2, 8, 72⟩,
  ⟨442, 400, 3, 8, 63⟩,
  ⟨442, 402, 2, 8, 68⟩,
  ⟨442, 416, 3, 8, 65⟩,
  ⟨442, 418, 2, 8, 68⟩,
  ⟨442, 424, 2, 8, 70⟩,
  ⟨442, 426, 2, 8, 72⟩]

theorem erdos1011PriceS9A5L7Range441Keys : erdos1011PriceS9A5L7Range441Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range441Domain 441 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range441Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range441Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range441 {R J : Nat}
    (hR : 441 ≤ R ∧ R < 443) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range441Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range441Keys erdos1011PriceS9A5L7Range441Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range441
