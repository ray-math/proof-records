import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range413Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range413Table : List Erdos1011PriceWitness := [
  ⟨413, 1, 6, 2, 34⟩,
  ⟨413, 4, 6, 4, 34⟩,
  ⟨413, 5, 4, 4, 56⟩,
  ⟨413, 8, 4, 6, 36⟩,
  ⟨413, 9, 4, 6, 54⟩,
  ⟨413, 16, 6, 4, 36⟩,
  ⟨413, 17, 4, 4, 54⟩,
  ⟨413, 20, 4, 4, 56⟩,
  ⟨413, 21, 4, 6, 66⟩,
  ⟨413, 128, 4, 6, 36⟩,
  ⟨413, 129, 4, 6, 54⟩,
  ⟨413, 132, 4, 6, 54⟩,
  ⟨413, 133, 4, 6, 66⟩,
  ⟨413, 136, 4, 6, 54⟩,
  ⟨413, 137, 4, 6, 66⟩,
  ⟨413, 144, 4, 6, 54⟩,
  ⟨413, 145, 4, 6, 64⟩,
  ⟨413, 148, 4, 6, 66⟩,
  ⟨413, 149, 4, 6, 72⟩,
  ⟨413, 256, 4, 6, 36⟩,
  ⟨413, 257, 4, 6, 54⟩,
  ⟨413, 260, 4, 6, 54⟩,
  ⟨413, 261, 4, 6, 66⟩,
  ⟨413, 264, 4, 6, 54⟩,
  ⟨413, 265, 4, 6, 66⟩,
  ⟨413, 272, 4, 6, 54⟩,
  ⟨413, 273, 4, 6, 64⟩,
  ⟨413, 276, 4, 6, 66⟩,
  ⟨413, 277, 4, 6, 72⟩,
  ⟨413, 384, 4, 6, 54⟩,
  ⟨413, 385, 4, 6, 66⟩,
  ⟨413, 388, 3, 8, 66⟩,
  ⟨413, 389, 2, 8, 72⟩,
  ⟨413, 392, 3, 8, 63⟩,
  ⟨413, 393, 2, 8, 68⟩,
  ⟨413, 400, 3, 8, 65⟩,
  ⟨413, 401, 2, 8, 68⟩,
  ⟨413, 404, 2, 8, 70⟩,
  ⟨413, 405, 2, 8, 72⟩,
  ⟨414, 2, 4, 4, 32⟩,
  ⟨414, 4, 4, 4, 32⟩,
  ⟨414, 8, 4, 4, 32⟩,
  ⟨414, 10, 4, 6, 50⟩,
  ⟨414, 16, 4, 4, 32⟩,
  ⟨414, 18, 4, 4, 50⟩,
  ⟨414, 20, 4, 6, 50⟩,
  ⟨414, 128, 4, 4, 32⟩,
  ⟨414, 130, 4, 6, 50⟩,
  ⟨414, 132, 4, 6, 50⟩,
  ⟨414, 136, 4, 6, 50⟩,
  ⟨414, 138, 4, 6, 64⟩,
  ⟨414, 144, 4, 6, 50⟩,
  ⟨414, 146, 4, 6, 62⟩,
  ⟨414, 148, 4, 6, 64⟩,
  ⟨414, 256, 4, 4, 32⟩,
  ⟨414, 258, 4, 6, 50⟩,
  ⟨414, 260, 4, 6, 50⟩,
  ⟨414, 264, 4, 6, 50⟩,
  ⟨414, 266, 4, 6, 64⟩,
  ⟨414, 272, 4, 6, 50⟩,
  ⟨414, 274, 4, 6, 62⟩,
  ⟨414, 276, 4, 6, 64⟩,
  ⟨414, 384, 4, 6, 50⟩,
  ⟨414, 386, 4, 6, 64⟩,
  ⟨414, 388, 3, 8, 63⟩,
  ⟨414, 392, 3, 8, 63⟩,
  ⟨414, 394, 3, 8, 70⟩,
  ⟨414, 400, 4, 6, 64⟩,
  ⟨414, 402, 2, 8, 70⟩,
  ⟨414, 404, 3, 8, 70⟩]

theorem erdos1011PriceS9A5L7Range413Keys : erdos1011PriceS9A5L7Range413Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range413Domain 413 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range413Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range413Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range413 {R J : Nat}
    (hR : 413 ≤ R ∧ R < 415) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range413Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range413Keys erdos1011PriceS9A5L7Range413Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range413
