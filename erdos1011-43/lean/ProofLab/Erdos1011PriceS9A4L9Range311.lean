import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range311Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range311Table : List Erdos1011PriceWitness := [
  ⟨311, 1, 4, 6, 34⟩,
  ⟨311, 2, 4, 6, 34⟩,
  ⟨311, 4, 6, 4, 34⟩,
  ⟨311, 5, 4, 6, 52⟩,
  ⟨311, 16, 6, 4, 34⟩,
  ⟨311, 17, 4, 6, 52⟩,
  ⟨311, 18, 4, 6, 52⟩,
  ⟨311, 20, 4, 4, 56⟩,
  ⟨311, 21, 4, 6, 66⟩,
  ⟨311, 32, 4, 4, 36⟩,
  ⟨311, 33, 4, 6, 52⟩,
  ⟨311, 34, 4, 6, 52⟩,
  ⟨311, 36, 4, 4, 54⟩,
  ⟨311, 37, 4, 6, 64⟩,
  ⟨311, 256, 4, 4, 36⟩,
  ⟨311, 258, 4, 6, 52⟩,
  ⟨311, 260, 4, 4, 54⟩,
  ⟨311, 272, 4, 4, 54⟩,
  ⟨311, 274, 4, 6, 64⟩,
  ⟨311, 276, 4, 6, 66⟩,
  ⟨311, 288, 4, 6, 52⟩,
  ⟨311, 290, 3, 6, 64⟩,
  ⟨311, 292, 4, 6, 62⟩,
  ⟨312, 8, 6, 6, 30⟩,
  ⟨312, 16, 6, 8, 28⟩,
  ⟨312, 32, 6, 6, 30⟩,
  ⟨312, 40, 6, 8, 44⟩,
  ⟨312, 256, 6, 6, 30⟩,
  ⟨312, 264, 6, 6, 44⟩,
  ⟨312, 272, 6, 8, 42⟩,
  ⟨312, 288, 6, 6, 42⟩,
  ⟨312, 296, 6, 8, 46⟩,
  ⟨313, 1, 6, 6, 30⟩,
  ⟨313, 8, 6, 6, 30⟩,
  ⟨313, 9, 6, 6, 48⟩,
  ⟨313, 16, 6, 6, 30⟩,
  ⟨313, 17, 4, 6, 52⟩,
  ⟨313, 32, 6, 6, 30⟩,
  ⟨313, 33, 6, 6, 50⟩,
  ⟨313, 40, 6, 6, 50⟩,
  ⟨313, 41, 4, 6, 60⟩,
  ⟨313, 256, 6, 6, 30⟩,
  ⟨313, 264, 6, 6, 50⟩,
  ⟨313, 272, 4, 6, 52⟩,
  ⟨313, 288, 6, 6, 48⟩,
  ⟨313, 296, 4, 6, 60⟩,
  ⟨314, 2, 6, 4, 34⟩,
  ⟨314, 8, 6, 6, 36⟩,
  ⟨314, 10, 6, 6, 54⟩,
  ⟨314, 16, 6, 8, 34⟩,
  ⟨314, 18, 6, 6, 54⟩,
  ⟨314, 32, 6, 6, 36⟩,
  ⟨314, 34, 6, 6, 54⟩,
  ⟨314, 40, 6, 6, 56⟩,
  ⟨314, 42, 6, 6, 64⟩,
  ⟨314, 256, 6, 4, 36⟩,
  ⟨314, 258, 6, 4, 54⟩,
  ⟨314, 264, 6, 6, 54⟩,
  ⟨314, 266, 6, 6, 62⟩,
  ⟨314, 272, 4, 8, 54⟩,
  ⟨314, 274, 4, 8, 62⟩,
  ⟨314, 288, 6, 6, 54⟩,
  ⟨314, 290, 6, 6, 60⟩,
  ⟨314, 296, 6, 6, 62⟩,
  ⟨314, 298, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range311Keys : erdos1011PriceS9A4L9Range311Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range311Domain 311 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range311Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range311Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range311 {R J : Nat}
    (hR : 311 ≤ R ∧ R < 315) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range311Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range311Keys erdos1011PriceS9A4L9Range311Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range311
