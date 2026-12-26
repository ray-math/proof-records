import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range461Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 6, 4, 34⟩,
  ⟨461, 4, 6, 4, 34⟩,
  ⟨461, 5, 4, 4, 56⟩,
  ⟨461, 8, 4, 4, 36⟩,
  ⟨461, 9, 4, 4, 54⟩,
  ⟨461, 64, 4, 4, 36⟩,
  ⟨461, 68, 4, 4, 54⟩,
  ⟨461, 72, 4, 6, 52⟩,
  ⟨461, 128, 4, 6, 34⟩,
  ⟨461, 129, 4, 6, 52⟩,
  ⟨461, 132, 4, 6, 52⟩,
  ⟨461, 133, 4, 6, 66⟩,
  ⟨461, 136, 4, 6, 52⟩,
  ⟨461, 137, 4, 6, 64⟩,
  ⟨461, 192, 4, 6, 52⟩,
  ⟨461, 196, 4, 6, 64⟩,
  ⟨461, 200, 3, 7, 64⟩,
  ⟨461, 256, 4, 6, 34⟩,
  ⟨461, 257, 4, 6, 52⟩,
  ⟨461, 260, 4, 6, 52⟩,
  ⟨461, 261, 4, 6, 66⟩,
  ⟨461, 264, 4, 6, 52⟩,
  ⟨461, 265, 4, 6, 64⟩,
  ⟨461, 320, 4, 6, 52⟩,
  ⟨461, 324, 4, 6, 64⟩,
  ⟨461, 328, 3, 7, 64⟩,
  ⟨461, 384, 4, 6, 52⟩,
  ⟨461, 385, 3, 8, 63⟩,
  ⟨461, 388, 3, 8, 63⟩,
  ⟨461, 389, 2, 8, 70⟩,
  ⟨461, 392, 3, 8, 62⟩,
  ⟨461, 393, 2, 8, 66⟩,
  ⟨461, 448, 3, 8, 62⟩,
  ⟨461, 452, 2, 8, 66⟩,
  ⟨461, 456, 2, 8, 66⟩,
  ⟨462, 2, 6, 4, 34⟩,
  ⟨462, 4, 4, 6, 36⟩,
  ⟨462, 8, 6, 4, 36⟩,
  ⟨462, 10, 4, 4, 56⟩,
  ⟨462, 64, 6, 2, 34⟩,
  ⟨462, 66, 4, 4, 56⟩,
  ⟨462, 68, 4, 6, 54⟩,
  ⟨462, 72, 4, 4, 54⟩,
  ⟨462, 74, 4, 6, 66⟩,
  ⟨462, 128, 4, 6, 36⟩,
  ⟨462, 130, 4, 6, 54⟩,
  ⟨462, 132, 4, 6, 54⟩,
  ⟨462, 136, 4, 6, 54⟩,
  ⟨462, 138, 4, 6, 66⟩,
  ⟨462, 192, 4, 6, 54⟩,
  ⟨462, 194, 4, 6, 66⟩,
  ⟨462, 196, 4, 6, 66⟩,
  ⟨462, 200, 4, 6, 64⟩,
  ⟨462, 202, 4, 6, 72⟩,
  ⟨462, 256, 4, 6, 36⟩,
  ⟨462, 258, 4, 6, 54⟩,
  ⟨462, 260, 4, 6, 54⟩,
  ⟨462, 264, 4, 6, 54⟩,
  ⟨462, 266, 4, 6, 66⟩,
  ⟨462, 320, 4, 6, 54⟩,
  ⟨462, 322, 4, 6, 66⟩,
  ⟨462, 324, 4, 6, 66⟩,
  ⟨462, 328, 4, 6, 64⟩,
  ⟨462, 330, 4, 6, 72⟩,
  ⟨462, 384, 4, 6, 54⟩,
  ⟨462, 386, 3, 8, 66⟩,
  ⟨462, 388, 3, 8, 63⟩,
  ⟨462, 392, 3, 8, 65⟩,
  ⟨462, 394, 2, 8, 70⟩,
  ⟨462, 448, 4, 6, 66⟩,
  ⟨462, 450, 2, 8, 72⟩,
  ⟨462, 452, 2, 8, 68⟩,
  ⟨462, 456, 2, 8, 68⟩,
  ⟨462, 458, 2, 8, 72⟩]

theorem erdos1011PriceS9A5L7Range461Keys : erdos1011PriceS9A5L7Range461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range461Domain 461 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range461Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 463) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range461Keys erdos1011PriceS9A5L7Range461Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range461
