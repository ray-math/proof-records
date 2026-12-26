import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range486Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range486Table : List Erdos1011PriceWitness := [
  ⟨486, 2, 6, 4, 34⟩,
  ⟨486, 4, 4, 4, 36⟩,
  ⟨486, 32, 4, 4, 36⟩,
  ⟨486, 34, 4, 4, 54⟩,
  ⟨486, 36, 4, 6, 52⟩,
  ⟨486, 64, 4, 6, 34⟩,
  ⟨486, 66, 4, 6, 52⟩,
  ⟨486, 68, 4, 6, 52⟩,
  ⟨486, 128, 4, 6, 34⟩,
  ⟨486, 130, 4, 6, 52⟩,
  ⟨486, 132, 4, 6, 52⟩,
  ⟨486, 160, 4, 6, 52⟩,
  ⟨486, 162, 4, 6, 64⟩,
  ⟨486, 164, 3, 6, 64⟩,
  ⟨486, 256, 6, 4, 34⟩,
  ⟨486, 258, 4, 4, 56⟩,
  ⟨486, 260, 4, 4, 54⟩,
  ⟨486, 288, 4, 4, 54⟩,
  ⟨486, 290, 4, 6, 66⟩,
  ⟨486, 292, 4, 6, 62⟩,
  ⟨486, 320, 4, 6, 52⟩,
  ⟨486, 322, 4, 6, 66⟩,
  ⟨486, 324, 4, 6, 64⟩,
  ⟨487, 1, 4, 4, 28⟩,
  ⟨487, 2, 4, 4, 28⟩,
  ⟨487, 4, 4, 2, 28⟩,
  ⟨487, 5, 3, 5, 50⟩,
  ⟨487, 32, 4, 2, 28⟩,
  ⟨487, 33, 3, 4, 50⟩,
  ⟨487, 34, 3, 5, 50⟩,
  ⟨487, 36, 3, 4, 48⟩,
  ⟨487, 37, 3, 5, 62⟩,
  ⟨487, 64, 4, 4, 28⟩,
  ⟨487, 65, 3, 5, 50⟩,
  ⟨487, 66, 3, 5, 50⟩,
  ⟨487, 68, 3, 5, 50⟩,
  ⟨487, 69, 3, 6, 63⟩,
  ⟨487, 128, 4, 4, 28⟩,
  ⟨487, 129, 3, 5, 50⟩,
  ⟨487, 130, 3, 5, 50⟩,
  ⟨487, 132, 3, 4, 50⟩,
  ⟨487, 133, 3, 6, 63⟩,
  ⟨487, 160, 3, 5, 50⟩,
  ⟨487, 161, 3, 6, 63⟩,
  ⟨487, 162, 3, 6, 63⟩,
  ⟨487, 164, 3, 5, 62⟩,
  ⟨487, 165, 3, 6, 72⟩,
  ⟨487, 256, 4, 4, 28⟩,
  ⟨487, 258, 3, 5, 50⟩,
  ⟨487, 260, 3, 4, 50⟩,
  ⟨487, 288, 3, 4, 50⟩,
  ⟨487, 290, 3, 6, 63⟩,
  ⟨487, 292, 3, 5, 62⟩,
  ⟨487, 320, 3, 5, 50⟩,
  ⟨487, 322, 3, 6, 64⟩,
  ⟨487, 324, 3, 6, 63⟩,
  ⟨488, 8, 6, 4, 32⟩,
  ⟨488, 32, 6, 4, 34⟩,
  ⟨488, 40, 6, 6, 52⟩,
  ⟨488, 64, 6, 6, 34⟩,
  ⟨488, 72, 6, 6, 52⟩,
  ⟨488, 128, 6, 6, 34⟩,
  ⟨488, 136, 6, 6, 52⟩,
  ⟨488, 160, 6, 6, 54⟩,
  ⟨488, 168, 6, 8, 62⟩,
  ⟨488, 256, 6, 6, 34⟩,
  ⟨488, 264, 6, 6, 52⟩,
  ⟨488, 288, 6, 6, 52⟩,
  ⟨488, 296, 6, 6, 60⟩,
  ⟨488, 320, 4, 8, 54⟩,
  ⟨488, 328, 4, 8, 62⟩]

theorem erdos1011PriceS9A4L9Range486Keys : erdos1011PriceS9A4L9Range486Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range486Domain 486 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range486Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range486Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range486 {R J : Nat}
    (hR : 486 ≤ R ∧ R < 489) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range486Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range486Keys erdos1011PriceS9A4L9Range486Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range486
