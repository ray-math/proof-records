import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range505Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range505Table : List Erdos1011PriceWitness := [
  ⟨505, 1, 4, 2, 28⟩,
  ⟨505, 8, 4, 2, 28⟩,
  ⟨505, 9, 3, 4, 48⟩,
  ⟨505, 16, 4, 4, 28⟩,
  ⟨505, 17, 3, 5, 50⟩,
  ⟨505, 32, 4, 4, 28⟩,
  ⟨505, 33, 3, 4, 50⟩,
  ⟨505, 40, 3, 5, 50⟩,
  ⟨505, 41, 3, 5, 62⟩,
  ⟨505, 64, 4, 4, 28⟩,
  ⟨505, 65, 3, 4, 50⟩,
  ⟨505, 72, 3, 4, 50⟩,
  ⟨505, 73, 3, 5, 62⟩,
  ⟨505, 80, 3, 5, 50⟩,
  ⟨505, 81, 3, 6, 63⟩,
  ⟨505, 128, 4, 4, 28⟩,
  ⟨505, 129, 3, 5, 50⟩,
  ⟨505, 136, 3, 4, 50⟩,
  ⟨505, 137, 3, 5, 62⟩,
  ⟨505, 144, 3, 5, 50⟩,
  ⟨505, 145, 3, 6, 63⟩,
  ⟨505, 160, 3, 5, 50⟩,
  ⟨505, 161, 3, 6, 63⟩,
  ⟨505, 168, 3, 6, 63⟩,
  ⟨505, 169, 3, 6, 72⟩,
  ⟨505, 256, 4, 4, 28⟩,
  ⟨505, 264, 3, 5, 50⟩,
  ⟨505, 272, 3, 5, 50⟩,
  ⟨505, 288, 3, 5, 50⟩,
  ⟨505, 296, 3, 6, 63⟩,
  ⟨505, 320, 3, 5, 50⟩,
  ⟨505, 328, 3, 6, 63⟩,
  ⟨505, 336, 3, 6, 64⟩,
  ⟨506, 2, 4, 0, 34⟩,
  ⟨506, 8, 4, 2, 36⟩,
  ⟨506, 10, 4, 2, 56⟩,
  ⟨506, 16, 4, 4, 36⟩,
  ⟨506, 18, 4, 4, 56⟩,
  ⟨506, 32, 4, 4, 36⟩,
  ⟨506, 34, 4, 4, 56⟩,
  ⟨506, 40, 4, 4, 58⟩,
  ⟨506, 42, 4, 4, 72⟩,
  ⟨506, 64, 4, 4, 36⟩,
  ⟨506, 66, 4, 4, 56⟩,
  ⟨506, 72, 4, 4, 58⟩,
  ⟨506, 74, 4, 4, 72⟩,
  ⟨506, 80, 3, 6, 58⟩,
  ⟨506, 82, 3, 6, 70⟩,
  ⟨506, 128, 4, 4, 36⟩,
  ⟨506, 130, 4, 4, 56⟩,
  ⟨506, 136, 4, 4, 58⟩,
  ⟨506, 138, 3, 5, 72⟩,
  ⟨506, 144, 3, 6, 56⟩,
  ⟨506, 146, 3, 6, 68⟩,
  ⟨506, 160, 3, 6, 58⟩,
  ⟨506, 162, 3, 6, 70⟩,
  ⟨506, 168, 3, 6, 71⟩,
  ⟨506, 170, 3, 6, 79⟩,
  ⟨506, 256, 4, 2, 36⟩,
  ⟨506, 258, 4, 2, 56⟩,
  ⟨506, 264, 4, 4, 56⟩,
  ⟨506, 266, 4, 4, 70⟩,
  ⟨506, 272, 4, 4, 58⟩,
  ⟨506, 274, 3, 5, 72⟩,
  ⟨506, 288, 4, 4, 58⟩,
  ⟨506, 290, 4, 4, 72⟩,
  ⟨506, 296, 4, 6, 72⟩,
  ⟨506, 298, 4, 6, 80⟩,
  ⟨506, 320, 4, 4, 58⟩,
  ⟨506, 322, 4, 4, 72⟩,
  ⟨506, 328, 4, 6, 72⟩,
  ⟨506, 330, 4, 6, 80⟩,
  ⟨506, 336, 3, 6, 71⟩,
  ⟨506, 338, 3, 6, 79⟩]

theorem erdos1011PriceS9A4L9Range505Keys : erdos1011PriceS9A4L9Range505Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range505Domain 505 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range505Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range505Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range505 {R J : Nat}
    (hR : 505 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range505Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range505Keys erdos1011PriceS9A4L9Range505Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range505
