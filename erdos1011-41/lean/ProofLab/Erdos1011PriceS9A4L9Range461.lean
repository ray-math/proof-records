import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range461Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 6, 4, 34⟩,
  ⟨461, 4, 6, 4, 34⟩,
  ⟨461, 5, 4, 4, 56⟩,
  ⟨461, 8, 4, 4, 36⟩,
  ⟨461, 9, 4, 4, 54⟩,
  ⟨461, 64, 4, 4, 36⟩,
  ⟨461, 65, 4, 4, 54⟩,
  ⟨461, 68, 4, 4, 54⟩,
  ⟨461, 69, 4, 6, 66⟩,
  ⟨461, 72, 4, 6, 52⟩,
  ⟨461, 73, 4, 6, 62⟩,
  ⟨461, 128, 4, 6, 34⟩,
  ⟨461, 129, 4, 6, 52⟩,
  ⟨461, 132, 4, 6, 52⟩,
  ⟨461, 133, 4, 6, 66⟩,
  ⟨461, 136, 4, 6, 52⟩,
  ⟨461, 137, 4, 6, 64⟩,
  ⟨461, 256, 4, 6, 34⟩,
  ⟨461, 260, 4, 6, 52⟩,
  ⟨461, 264, 4, 6, 52⟩,
  ⟨461, 320, 4, 6, 52⟩,
  ⟨461, 324, 4, 6, 64⟩,
  ⟨461, 328, 3, 6, 64⟩,
  ⟨462, 2, 6, 4, 34⟩,
  ⟨462, 4, 4, 6, 34⟩,
  ⟨462, 8, 4, 4, 36⟩,
  ⟨462, 10, 4, 4, 54⟩,
  ⟨462, 64, 4, 4, 36⟩,
  ⟨462, 66, 4, 4, 54⟩,
  ⟨462, 68, 4, 6, 52⟩,
  ⟨462, 72, 4, 6, 52⟩,
  ⟨462, 74, 4, 6, 62⟩,
  ⟨462, 128, 4, 6, 34⟩,
  ⟨462, 130, 4, 6, 52⟩,
  ⟨462, 132, 4, 6, 52⟩,
  ⟨462, 136, 4, 6, 52⟩,
  ⟨462, 138, 4, 6, 64⟩,
  ⟨462, 256, 6, 4, 34⟩,
  ⟨462, 258, 4, 4, 56⟩,
  ⟨462, 260, 4, 6, 52⟩,
  ⟨462, 264, 4, 4, 54⟩,
  ⟨462, 266, 4, 6, 66⟩,
  ⟨462, 320, 4, 4, 54⟩,
  ⟨462, 322, 4, 6, 66⟩,
  ⟨462, 324, 4, 6, 64⟩,
  ⟨462, 328, 4, 6, 62⟩,
  ⟨462, 330, 4, 6, 70⟩,
  ⟨463, 1, 4, 4, 28⟩,
  ⟨463, 2, 4, 4, 28⟩,
  ⟨463, 4, 4, 4, 28⟩,
  ⟨463, 5, 3, 5, 50⟩,
  ⟨463, 8, 4, 2, 28⟩,
  ⟨463, 9, 3, 4, 50⟩,
  ⟨463, 10, 3, 5, 50⟩,
  ⟨463, 64, 4, 2, 28⟩,
  ⟨463, 65, 3, 4, 50⟩,
  ⟨463, 66, 3, 4, 50⟩,
  ⟨463, 68, 3, 5, 50⟩,
  ⟨463, 69, 3, 6, 63⟩,
  ⟨463, 72, 3, 4, 48⟩,
  ⟨463, 73, 3, 5, 62⟩,
  ⟨463, 74, 3, 5, 62⟩,
  ⟨463, 128, 4, 4, 28⟩,
  ⟨463, 129, 3, 5, 50⟩,
  ⟨463, 130, 3, 5, 50⟩,
  ⟨463, 132, 3, 5, 50⟩,
  ⟨463, 133, 3, 6, 64⟩,
  ⟨463, 136, 3, 5, 50⟩,
  ⟨463, 137, 3, 6, 63⟩,
  ⟨463, 138, 3, 6, 63⟩,
  ⟨463, 256, 4, 4, 28⟩,
  ⟨463, 258, 3, 5, 50⟩,
  ⟨463, 260, 3, 5, 50⟩,
  ⟨463, 264, 3, 4, 50⟩,
  ⟨463, 266, 3, 6, 63⟩,
  ⟨463, 320, 3, 5, 50⟩,
  ⟨463, 322, 3, 6, 63⟩,
  ⟨463, 324, 3, 6, 63⟩,
  ⟨463, 328, 3, 5, 62⟩,
  ⟨463, 330, 3, 6, 72⟩]

theorem erdos1011PriceS9A4L9Range461Keys : erdos1011PriceS9A4L9Range461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range461Domain 461 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range461Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 464) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range461Keys erdos1011PriceS9A4L9Range461Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range461
