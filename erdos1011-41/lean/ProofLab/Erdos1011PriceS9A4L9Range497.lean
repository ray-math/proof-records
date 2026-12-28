import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range497Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range497Table : List Erdos1011PriceWitness := [
  ⟨497, 1, 4, 4, 32⟩,
  ⟨497, 16, 4, 4, 32⟩,
  ⟨497, 17, 4, 4, 50⟩,
  ⟨497, 32, 4, 4, 32⟩,
  ⟨497, 33, 4, 6, 50⟩,
  ⟨497, 64, 4, 4, 32⟩,
  ⟨497, 65, 4, 6, 50⟩,
  ⟨497, 80, 4, 6, 50⟩,
  ⟨497, 81, 4, 6, 62⟩,
  ⟨497, 128, 4, 4, 32⟩,
  ⟨497, 129, 4, 6, 50⟩,
  ⟨497, 144, 4, 6, 50⟩,
  ⟨497, 145, 4, 6, 62⟩,
  ⟨497, 160, 4, 6, 50⟩,
  ⟨497, 161, 4, 6, 64⟩,
  ⟨497, 256, 4, 4, 32⟩,
  ⟨497, 272, 4, 6, 50⟩,
  ⟨497, 288, 4, 6, 50⟩,
  ⟨497, 320, 4, 6, 50⟩,
  ⟨497, 336, 4, 6, 64⟩,
  ⟨498, 2, 6, 2, 34⟩,
  ⟨498, 16, 6, 4, 36⟩,
  ⟨498, 18, 4, 4, 54⟩,
  ⟨498, 32, 4, 6, 36⟩,
  ⟨498, 34, 4, 6, 54⟩,
  ⟨498, 64, 4, 6, 36⟩,
  ⟨498, 66, 4, 6, 54⟩,
  ⟨498, 80, 4, 6, 54⟩,
  ⟨498, 82, 4, 6, 64⟩,
  ⟨498, 128, 4, 6, 36⟩,
  ⟨498, 130, 4, 6, 54⟩,
  ⟨498, 144, 4, 6, 54⟩,
  ⟨498, 146, 4, 6, 64⟩,
  ⟨498, 160, 4, 6, 54⟩,
  ⟨498, 162, 4, 6, 66⟩,
  ⟨498, 256, 6, 4, 34⟩,
  ⟨498, 258, 4, 4, 56⟩,
  ⟨498, 272, 4, 4, 56⟩,
  ⟨498, 274, 4, 6, 66⟩,
  ⟨498, 288, 4, 6, 54⟩,
  ⟨498, 290, 4, 6, 66⟩,
  ⟨498, 320, 4, 6, 54⟩,
  ⟨498, 322, 4, 6, 66⟩,
  ⟨498, 336, 4, 6, 66⟩,
  ⟨498, 338, 4, 6, 72⟩,
  ⟨499, 1, 4, 4, 28⟩,
  ⟨499, 2, 4, 2, 28⟩,
  ⟨499, 16, 4, 2, 28⟩,
  ⟨499, 17, 3, 5, 50⟩,
  ⟨499, 18, 3, 4, 48⟩,
  ⟨499, 32, 4, 4, 28⟩,
  ⟨499, 33, 3, 5, 50⟩,
  ⟨499, 34, 3, 5, 50⟩,
  ⟨499, 64, 4, 4, 28⟩,
  ⟨499, 65, 3, 5, 50⟩,
  ⟨499, 66, 3, 4, 50⟩,
  ⟨499, 80, 3, 5, 50⟩,
  ⟨499, 81, 3, 6, 63⟩,
  ⟨499, 82, 3, 5, 62⟩,
  ⟨499, 128, 4, 4, 28⟩,
  ⟨499, 129, 3, 5, 50⟩,
  ⟨499, 130, 3, 4, 50⟩,
  ⟨499, 144, 3, 4, 50⟩,
  ⟨499, 145, 3, 6, 63⟩,
  ⟨499, 146, 3, 5, 62⟩,
  ⟨499, 160, 3, 5, 50⟩,
  ⟨499, 161, 3, 6, 64⟩,
  ⟨499, 162, 3, 6, 63⟩,
  ⟨499, 256, 4, 4, 28⟩,
  ⟨499, 258, 3, 5, 50⟩,
  ⟨499, 272, 3, 4, 50⟩,
  ⟨499, 274, 3, 5, 62⟩,
  ⟨499, 288, 3, 5, 50⟩,
  ⟨499, 290, 3, 6, 63⟩,
  ⟨499, 320, 3, 5, 50⟩,
  ⟨499, 322, 3, 6, 63⟩,
  ⟨499, 336, 3, 6, 63⟩,
  ⟨499, 338, 3, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range497Keys : erdos1011PriceS9A4L9Range497Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range497Domain 497 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range497Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range497Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range497 {R J : Nat}
    (hR : 497 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range497Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range497Keys erdos1011PriceS9A4L9Range497Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range497
