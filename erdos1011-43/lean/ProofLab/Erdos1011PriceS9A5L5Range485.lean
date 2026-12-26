import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range485Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range485Table : List Erdos1011PriceWitness := [
  ⟨485, 1, 6, 2, 34⟩,
  ⟨485, 4, 6, 2, 34⟩,
  ⟨485, 5, 4, 4, 56⟩,
  ⟨485, 32, 6, 6, 36⟩,
  ⟨485, 33, 4, 6, 56⟩,
  ⟨485, 36, 4, 6, 56⟩,
  ⟨485, 37, 4, 6, 66⟩,
  ⟨485, 64, 6, 6, 36⟩,
  ⟨485, 65, 4, 6, 56⟩,
  ⟨485, 68, 4, 6, 56⟩,
  ⟨485, 69, 4, 6, 66⟩,
  ⟨485, 96, 4, 6, 56⟩,
  ⟨485, 97, 4, 6, 68⟩,
  ⟨485, 100, 4, 6, 68⟩,
  ⟨485, 101, 4, 8, 72⟩,
  ⟨485, 128, 6, 6, 36⟩,
  ⟨485, 129, 4, 6, 56⟩,
  ⟨485, 132, 4, 6, 56⟩,
  ⟨485, 133, 4, 6, 66⟩,
  ⟨485, 160, 4, 6, 56⟩,
  ⟨485, 161, 4, 6, 68⟩,
  ⟨485, 164, 4, 6, 68⟩,
  ⟨485, 165, 4, 8, 72⟩,
  ⟨485, 192, 4, 6, 56⟩,
  ⟨485, 193, 4, 6, 68⟩,
  ⟨485, 196, 4, 6, 68⟩,
  ⟨485, 197, 4, 8, 72⟩,
  ⟨485, 224, 3, 8, 66⟩,
  ⟨485, 225, 2, 8, 72⟩,
  ⟨485, 228, 2, 8, 72⟩,
  ⟨485, 229, 2, 8, 74⟩,
  ⟨485, 256, 6, 6, 36⟩,
  ⟨485, 257, 4, 6, 56⟩,
  ⟨485, 260, 4, 6, 56⟩,
  ⟨485, 261, 4, 6, 66⟩,
  ⟨485, 288, 4, 6, 56⟩,
  ⟨485, 289, 4, 6, 68⟩,
  ⟨485, 292, 4, 6, 68⟩,
  ⟨485, 293, 4, 8, 72⟩,
  ⟨485, 320, 4, 6, 56⟩,
  ⟨485, 321, 4, 6, 68⟩,
  ⟨485, 324, 4, 6, 68⟩,
  ⟨485, 325, 4, 8, 72⟩,
  ⟨485, 352, 3, 8, 66⟩,
  ⟨485, 353, 2, 8, 72⟩,
  ⟨485, 356, 2, 8, 72⟩,
  ⟨485, 357, 2, 8, 74⟩,
  ⟨485, 384, 4, 6, 56⟩,
  ⟨485, 385, 4, 6, 68⟩,
  ⟨485, 388, 4, 6, 68⟩,
  ⟨485, 389, 4, 8, 72⟩,
  ⟨485, 416, 3, 8, 66⟩,
  ⟨485, 417, 2, 8, 72⟩,
  ⟨485, 420, 2, 8, 72⟩,
  ⟨485, 421, 2, 8, 74⟩,
  ⟨485, 448, 3, 8, 66⟩,
  ⟨485, 449, 2, 8, 72⟩,
  ⟨485, 452, 2, 8, 72⟩,
  ⟨485, 453, 2, 8, 74⟩,
  ⟨485, 480, 0, 10, 56⟩,
  ⟨485, 481, 0, 10, 56⟩,
  ⟨485, 484, 0, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range485Keys : erdos1011PriceS9A5L5Range485Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range485Domain 485 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range485Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range485Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range485 {R J : Nat}
    (hR : 485 ≤ R ∧ R < 486) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range485Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range485Keys erdos1011PriceS9A5L5Range485Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range485
