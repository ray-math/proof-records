import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range318Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range318Table : List Erdos1011PriceWitness := [
  ⟨318, 2, 6, 4, 34⟩,
  ⟨318, 4, 4, 6, 36⟩,
  ⟨318, 8, 4, 6, 36⟩,
  ⟨318, 10, 4, 6, 54⟩,
  ⟨318, 16, 4, 6, 36⟩,
  ⟨318, 18, 4, 6, 54⟩,
  ⟨318, 20, 4, 6, 54⟩,
  ⟨318, 32, 6, 4, 36⟩,
  ⟨318, 34, 4, 4, 56⟩,
  ⟨318, 36, 4, 6, 54⟩,
  ⟨318, 40, 4, 6, 54⟩,
  ⟨318, 42, 4, 6, 66⟩,
  ⟨318, 256, 6, 2, 34⟩,
  ⟨318, 258, 4, 4, 56⟩,
  ⟨318, 260, 4, 6, 54⟩,
  ⟨318, 264, 4, 6, 54⟩,
  ⟨318, 266, 4, 6, 66⟩,
  ⟨318, 272, 4, 6, 54⟩,
  ⟨318, 274, 4, 6, 66⟩,
  ⟨318, 276, 4, 6, 66⟩,
  ⟨318, 288, 4, 4, 54⟩,
  ⟨318, 290, 4, 6, 66⟩,
  ⟨318, 292, 4, 6, 64⟩,
  ⟨318, 296, 4, 6, 64⟩,
  ⟨318, 298, 4, 6, 72⟩,
  ⟨319, 1, 4, 4, 28⟩,
  ⟨319, 2, 4, 4, 28⟩,
  ⟨319, 4, 4, 4, 28⟩,
  ⟨319, 5, 3, 5, 50⟩,
  ⟨319, 8, 4, 4, 28⟩,
  ⟨319, 9, 3, 5, 50⟩,
  ⟨319, 10, 3, 5, 50⟩,
  ⟨319, 16, 4, 4, 28⟩,
  ⟨319, 17, 3, 5, 50⟩,
  ⟨319, 18, 3, 5, 50⟩,
  ⟨319, 20, 3, 5, 50⟩,
  ⟨319, 21, 3, 6, 64⟩,
  ⟨319, 32, 4, 2, 28⟩,
  ⟨319, 33, 3, 5, 50⟩,
  ⟨319, 34, 3, 4, 50⟩,
  ⟨319, 36, 3, 4, 50⟩,
  ⟨319, 37, 3, 6, 63⟩,
  ⟨319, 40, 3, 5, 50⟩,
  ⟨319, 41, 3, 6, 63⟩,
  ⟨319, 42, 3, 6, 63⟩,
  ⟨319, 256, 4, 2, 28⟩,
  ⟨319, 258, 3, 5, 50⟩,
  ⟨319, 260, 3, 4, 50⟩,
  ⟨319, 264, 3, 4, 50⟩,
  ⟨319, 266, 3, 6, 63⟩,
  ⟨319, 272, 3, 5, 50⟩,
  ⟨319, 274, 3, 6, 63⟩,
  ⟨319, 276, 3, 6, 63⟩,
  ⟨319, 288, 3, 4, 48⟩,
  ⟨319, 290, 3, 5, 62⟩,
  ⟨319, 292, 3, 5, 62⟩,
  ⟨319, 296, 3, 5, 62⟩,
  ⟨319, 298, 3, 6, 72⟩,
  ⟨320, 64, 6, 6, 16⟩,
  ⟨320, 256, 6, 6, 16⟩,
  ⟨320, 320, 0, 8, 16⟩,
  ⟨321, 1, 6, 8, 22⟩,
  ⟨321, 64, 8, 6, 22⟩,
  ⟨321, 65, 6, 8, 30⟩,
  ⟨321, 256, 8, 6, 24⟩,
  ⟨321, 320, 8, 8, 32⟩,
  ⟨322, 2, 6, 6, 22⟩,
  ⟨322, 64, 6, 6, 22⟩,
  ⟨322, 66, 6, 6, 28⟩,
  ⟨322, 256, 6, 6, 22⟩,
  ⟨322, 258, 6, 6, 30⟩,
  ⟨322, 320, 6, 6, 30⟩,
  ⟨322, 322, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L9Range318Keys : erdos1011PriceS9A4L9Range318Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range318Domain 318 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range318Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range318Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range318 {R J : Nat}
    (hR : 318 ≤ R ∧ R < 323) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range318Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range318Keys erdos1011PriceS9A4L9Range318Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range318
