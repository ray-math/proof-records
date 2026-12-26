import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range485Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range485Table : List Erdos1011PriceWitness := [
  ⟨485, 1, 6, 4, 34⟩,
  ⟨485, 4, 6, 2, 34⟩,
  ⟨485, 5, 4, 4, 56⟩,
  ⟨485, 32, 6, 4, 36⟩,
  ⟨485, 33, 4, 4, 56⟩,
  ⟨485, 36, 4, 4, 54⟩,
  ⟨485, 37, 4, 6, 66⟩,
  ⟨485, 64, 4, 6, 36⟩,
  ⟨485, 68, 4, 6, 54⟩,
  ⟨485, 128, 4, 6, 36⟩,
  ⟨485, 129, 4, 6, 54⟩,
  ⟨485, 132, 4, 6, 54⟩,
  ⟨485, 133, 4, 6, 66⟩,
  ⟨485, 160, 4, 6, 54⟩,
  ⟨485, 161, 4, 6, 66⟩,
  ⟨485, 164, 4, 6, 64⟩,
  ⟨485, 165, 4, 6, 72⟩,
  ⟨485, 192, 4, 6, 54⟩,
  ⟨485, 196, 4, 6, 66⟩,
  ⟨485, 256, 4, 6, 36⟩,
  ⟨485, 257, 4, 6, 54⟩,
  ⟨485, 260, 4, 6, 54⟩,
  ⟨485, 261, 4, 6, 66⟩,
  ⟨485, 288, 4, 6, 54⟩,
  ⟨485, 289, 4, 6, 66⟩,
  ⟨485, 292, 4, 6, 64⟩,
  ⟨485, 293, 4, 6, 72⟩,
  ⟨485, 320, 4, 6, 54⟩,
  ⟨485, 324, 4, 6, 66⟩,
  ⟨485, 384, 4, 6, 54⟩,
  ⟨485, 385, 3, 8, 66⟩,
  ⟨485, 388, 4, 6, 66⟩,
  ⟨485, 389, 2, 8, 72⟩,
  ⟨485, 416, 3, 8, 65⟩,
  ⟨485, 417, 2, 8, 70⟩,
  ⟨485, 420, 2, 8, 68⟩,
  ⟨485, 421, 2, 8, 72⟩,
  ⟨485, 448, 3, 8, 63⟩,
  ⟨485, 452, 2, 8, 68⟩,
  ⟨486, 2, 6, 4, 34⟩,
  ⟨486, 4, 4, 4, 36⟩,
  ⟨486, 32, 4, 4, 36⟩,
  ⟨486, 34, 4, 4, 54⟩,
  ⟨486, 36, 4, 6, 52⟩,
  ⟨486, 64, 6, 4, 34⟩,
  ⟨486, 66, 4, 4, 56⟩,
  ⟨486, 68, 4, 4, 54⟩,
  ⟨486, 128, 4, 6, 34⟩,
  ⟨486, 130, 4, 6, 52⟩,
  ⟨486, 132, 4, 6, 52⟩,
  ⟨486, 160, 4, 6, 52⟩,
  ⟨486, 162, 4, 6, 64⟩,
  ⟨486, 164, 3, 7, 64⟩,
  ⟨486, 192, 4, 6, 52⟩,
  ⟨486, 194, 4, 6, 66⟩,
  ⟨486, 196, 4, 6, 64⟩,
  ⟨486, 256, 4, 6, 34⟩,
  ⟨486, 258, 4, 6, 52⟩,
  ⟨486, 260, 4, 6, 52⟩,
  ⟨486, 288, 4, 6, 52⟩,
  ⟨486, 290, 4, 6, 64⟩,
  ⟨486, 292, 3, 7, 64⟩,
  ⟨486, 320, 4, 6, 52⟩,
  ⟨486, 322, 4, 6, 66⟩,
  ⟨486, 324, 4, 6, 64⟩,
  ⟨486, 384, 4, 6, 52⟩,
  ⟨486, 386, 3, 8, 63⟩,
  ⟨486, 388, 3, 8, 62⟩,
  ⟨486, 416, 3, 8, 62⟩,
  ⟨486, 418, 2, 8, 66⟩,
  ⟨486, 420, 2, 8, 66⟩,
  ⟨486, 448, 3, 8, 63⟩,
  ⟨486, 450, 2, 8, 70⟩,
  ⟨486, 452, 2, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range485Keys : erdos1011PriceS9A5L7Range485Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range485Domain 485 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range485Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range485Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range485 {R J : Nat}
    (hR : 485 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range485Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range485Keys erdos1011PriceS9A5L7Range485Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range485
