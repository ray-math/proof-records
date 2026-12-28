import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range414Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range414Table : List Erdos1011PriceWitness := [
  ⟨414, 2, 6, 4, 34⟩,
  ⟨414, 4, 4, 6, 34⟩,
  ⟨414, 8, 4, 6, 34⟩,
  ⟨414, 10, 4, 6, 52⟩,
  ⟨414, 16, 4, 4, 36⟩,
  ⟨414, 18, 4, 4, 54⟩,
  ⟨414, 20, 4, 6, 52⟩,
  ⟨414, 128, 4, 4, 36⟩,
  ⟨414, 130, 4, 4, 54⟩,
  ⟨414, 132, 4, 6, 52⟩,
  ⟨414, 136, 4, 6, 52⟩,
  ⟨414, 138, 4, 6, 64⟩,
  ⟨414, 144, 4, 6, 52⟩,
  ⟨414, 146, 4, 6, 62⟩,
  ⟨414, 148, 3, 6, 64⟩,
  ⟨414, 256, 6, 4, 34⟩,
  ⟨414, 258, 4, 4, 56⟩,
  ⟨414, 260, 4, 6, 52⟩,
  ⟨414, 264, 4, 6, 52⟩,
  ⟨414, 266, 4, 6, 66⟩,
  ⟨414, 272, 4, 4, 54⟩,
  ⟨414, 274, 4, 6, 66⟩,
  ⟨414, 276, 4, 6, 64⟩,
  ⟨415, 1, 4, 4, 28⟩,
  ⟨415, 2, 4, 4, 28⟩,
  ⟨415, 4, 4, 4, 28⟩,
  ⟨415, 5, 3, 5, 50⟩,
  ⟨415, 8, 4, 4, 28⟩,
  ⟨415, 9, 3, 5, 50⟩,
  ⟨415, 10, 3, 5, 50⟩,
  ⟨415, 16, 4, 2, 28⟩,
  ⟨415, 17, 3, 4, 50⟩,
  ⟨415, 18, 3, 4, 50⟩,
  ⟨415, 20, 3, 5, 50⟩,
  ⟨415, 21, 3, 6, 63⟩,
  ⟨415, 128, 4, 2, 28⟩,
  ⟨415, 129, 3, 5, 50⟩,
  ⟨415, 130, 3, 4, 50⟩,
  ⟨415, 132, 3, 4, 50⟩,
  ⟨415, 133, 3, 6, 63⟩,
  ⟨415, 136, 3, 5, 50⟩,
  ⟨415, 137, 3, 6, 63⟩,
  ⟨415, 138, 3, 6, 63⟩,
  ⟨415, 144, 3, 4, 48⟩,
  ⟨415, 145, 3, 5, 62⟩,
  ⟨415, 146, 3, 5, 62⟩,
  ⟨415, 148, 3, 5, 62⟩,
  ⟨415, 149, 3, 6, 72⟩,
  ⟨415, 256, 4, 4, 28⟩,
  ⟨415, 258, 3, 5, 50⟩,
  ⟨415, 260, 3, 5, 50⟩,
  ⟨415, 264, 3, 5, 50⟩,
  ⟨415, 266, 3, 6, 64⟩,
  ⟨415, 272, 3, 5, 50⟩,
  ⟨415, 274, 3, 6, 63⟩,
  ⟨415, 276, 3, 6, 63⟩,
  ⟨416, 32, 8, 6, 22⟩,
  ⟨416, 128, 8, 6, 24⟩,
  ⟨416, 160, 8, 8, 32⟩,
  ⟨416, 256, 6, 8, 22⟩,
  ⟨416, 288, 6, 8, 30⟩,
  ⟨417, 1, 6, 6, 32⟩,
  ⟨417, 32, 8, 4, 30⟩,
  ⟨417, 33, 6, 6, 44⟩,
  ⟨417, 128, 8, 6, 30⟩,
  ⟨417, 129, 6, 6, 46⟩,
  ⟨417, 160, 6, 6, 46⟩,
  ⟨417, 161, 6, 8, 48⟩,
  ⟨417, 256, 6, 8, 28⟩,
  ⟨417, 288, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range414Keys : erdos1011PriceS9A4L9Range414Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range414Domain 414 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range414Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range414Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range414 {R J : Nat}
    (hR : 414 ≤ R ∧ R < 418) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range414Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range414Keys erdos1011PriceS9A4L9Range414Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range414
