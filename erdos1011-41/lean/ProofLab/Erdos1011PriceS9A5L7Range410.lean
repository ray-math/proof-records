import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range410Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range410Table : List Erdos1011PriceWitness := [
  ⟨410, 2, 6, 4, 32⟩,
  ⟨410, 8, 6, 4, 34⟩,
  ⟨410, 10, 6, 6, 52⟩,
  ⟨410, 16, 6, 6, 34⟩,
  ⟨410, 18, 6, 6, 52⟩,
  ⟨410, 128, 6, 6, 34⟩,
  ⟨410, 130, 6, 6, 52⟩,
  ⟨410, 136, 6, 6, 54⟩,
  ⟨410, 138, 6, 8, 62⟩,
  ⟨410, 144, 4, 8, 54⟩,
  ⟨410, 146, 4, 8, 62⟩,
  ⟨410, 256, 6, 6, 34⟩,
  ⟨410, 258, 6, 6, 52⟩,
  ⟨410, 264, 6, 6, 54⟩,
  ⟨410, 266, 6, 8, 62⟩,
  ⟨410, 272, 4, 8, 54⟩,
  ⟨410, 274, 4, 8, 62⟩,
  ⟨410, 384, 4, 8, 48⟩,
  ⟨410, 386, 4, 8, 56⟩,
  ⟨410, 392, 4, 8, 56⟩,
  ⟨410, 394, 4, 8, 60⟩,
  ⟨410, 400, 3, 8, 56⟩,
  ⟨410, 402, 2, 8, 58⟩,
  ⟨411, 1, 4, 4, 36⟩,
  ⟨411, 2, 6, 4, 34⟩,
  ⟨411, 8, 6, 4, 34⟩,
  ⟨411, 9, 4, 4, 54⟩,
  ⟨411, 10, 4, 4, 56⟩,
  ⟨411, 16, 4, 4, 36⟩,
  ⟨411, 17, 4, 6, 52⟩,
  ⟨411, 18, 4, 4, 54⟩,
  ⟨411, 128, 4, 6, 34⟩,
  ⟨411, 129, 4, 6, 52⟩,
  ⟨411, 130, 4, 6, 52⟩,
  ⟨411, 136, 4, 6, 52⟩,
  ⟨411, 137, 4, 6, 64⟩,
  ⟨411, 138, 4, 6, 66⟩,
  ⟨411, 144, 4, 6, 52⟩,
  ⟨411, 145, 3, 7, 64⟩,
  ⟨411, 146, 4, 6, 64⟩,
  ⟨411, 256, 4, 6, 34⟩,
  ⟨411, 257, 4, 6, 52⟩,
  ⟨411, 258, 4, 6, 52⟩,
  ⟨411, 264, 4, 6, 52⟩,
  ⟨411, 265, 4, 6, 64⟩,
  ⟨411, 266, 4, 6, 66⟩,
  ⟨411, 272, 4, 6, 52⟩,
  ⟨411, 273, 3, 7, 64⟩,
  ⟨411, 274, 4, 6, 64⟩,
  ⟨411, 384, 4, 6, 52⟩,
  ⟨411, 385, 3, 8, 62⟩,
  ⟨411, 386, 3, 8, 63⟩,
  ⟨411, 392, 3, 8, 63⟩,
  ⟨411, 393, 2, 8, 66⟩,
  ⟨411, 394, 2, 8, 70⟩,
  ⟨411, 400, 3, 8, 62⟩,
  ⟨411, 401, 2, 8, 66⟩,
  ⟨411, 402, 2, 8, 66⟩,
  ⟨412, 4, 6, 4, 30⟩,
  ⟨412, 8, 6, 6, 30⟩,
  ⟨412, 16, 6, 4, 30⟩,
  ⟨412, 20, 6, 6, 48⟩,
  ⟨412, 128, 6, 6, 30⟩,
  ⟨412, 132, 6, 6, 50⟩,
  ⟨412, 136, 4, 8, 50⟩,
  ⟨412, 144, 6, 6, 50⟩,
  ⟨412, 148, 4, 8, 60⟩,
  ⟨412, 256, 6, 6, 30⟩,
  ⟨412, 260, 6, 6, 50⟩,
  ⟨412, 264, 4, 8, 50⟩,
  ⟨412, 272, 6, 6, 50⟩,
  ⟨412, 276, 4, 8, 60⟩,
  ⟨412, 384, 4, 8, 50⟩,
  ⟨412, 388, 4, 8, 58⟩,
  ⟨412, 392, 4, 8, 58⟩,
  ⟨412, 400, 4, 8, 58⟩,
  ⟨412, 404, 4, 8, 62⟩]

theorem erdos1011PriceS9A5L7Range410Keys : erdos1011PriceS9A5L7Range410Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range410Domain 410 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range410Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range410Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range410 {R J : Nat}
    (hR : 410 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range410Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range410Keys erdos1011PriceS9A5L7Range410Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range410
