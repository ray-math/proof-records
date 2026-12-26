import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range476Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range476Table : List Erdos1011PriceWitness := [
  ⟨476, 4, 4, 4, 36⟩,
  ⟨476, 8, 4, 6, 34⟩,
  ⟨476, 16, 6, 4, 34⟩,
  ⟨476, 20, 4, 4, 54⟩,
  ⟨476, 64, 6, 4, 34⟩,
  ⟨476, 68, 4, 4, 54⟩,
  ⟨476, 72, 4, 6, 52⟩,
  ⟨476, 80, 4, 4, 56⟩,
  ⟨476, 84, 4, 6, 66⟩,
  ⟨476, 128, 4, 6, 34⟩,
  ⟨476, 132, 4, 6, 52⟩,
  ⟨476, 136, 4, 6, 52⟩,
  ⟨476, 144, 4, 6, 52⟩,
  ⟨476, 148, 4, 6, 64⟩,
  ⟨476, 256, 4, 4, 36⟩,
  ⟨476, 260, 4, 6, 52⟩,
  ⟨476, 264, 4, 6, 52⟩,
  ⟨476, 272, 4, 4, 54⟩,
  ⟨476, 276, 4, 6, 62⟩,
  ⟨476, 320, 4, 4, 54⟩,
  ⟨476, 324, 4, 6, 62⟩,
  ⟨476, 328, 4, 6, 64⟩,
  ⟨476, 336, 4, 6, 66⟩,
  ⟨476, 340, 4, 6, 70⟩,
  ⟨477, 1, 4, 2, 34⟩,
  ⟨477, 4, 4, 2, 34⟩,
  ⟨477, 5, 4, 4, 56⟩,
  ⟨477, 8, 4, 4, 34⟩,
  ⟨477, 9, 3, 5, 55⟩,
  ⟨477, 16, 4, 2, 34⟩,
  ⟨477, 17, 4, 4, 54⟩,
  ⟨477, 20, 4, 4, 54⟩,
  ⟨477, 21, 4, 4, 70⟩,
  ⟨477, 64, 4, 2, 34⟩,
  ⟨477, 65, 4, 4, 54⟩,
  ⟨477, 68, 4, 4, 54⟩,
  ⟨477, 69, 4, 4, 70⟩,
  ⟨477, 72, 3, 5, 55⟩,
  ⟨477, 73, 3, 6, 66⟩,
  ⟨477, 80, 4, 4, 56⟩,
  ⟨477, 81, 4, 4, 70⟩,
  ⟨477, 84, 4, 4, 70⟩,
  ⟨477, 85, 4, 6, 80⟩,
  ⟨477, 128, 4, 4, 34⟩,
  ⟨477, 129, 4, 4, 56⟩,
  ⟨477, 132, 4, 4, 56⟩,
  ⟨477, 133, 3, 6, 70⟩,
  ⟨477, 136, 3, 6, 53⟩,
  ⟨477, 137, 3, 6, 66⟩,
  ⟨477, 144, 4, 4, 56⟩,
  ⟨477, 145, 3, 6, 68⟩,
  ⟨477, 148, 3, 6, 68⟩,
  ⟨477, 149, 3, 6, 77⟩,
  ⟨477, 256, 4, 4, 34⟩,
  ⟨477, 260, 4, 4, 56⟩,
  ⟨477, 264, 3, 6, 53⟩,
  ⟨477, 272, 4, 4, 56⟩,
  ⟨477, 276, 3, 6, 68⟩,
  ⟨477, 320, 4, 4, 56⟩,
  ⟨477, 324, 3, 6, 68⟩,
  ⟨477, 328, 3, 6, 66⟩,
  ⟨477, 336, 3, 6, 70⟩,
  ⟨477, 340, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range476Keys : erdos1011PriceS9A4L9Range476Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range476Domain 476 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range476Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range476Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range476 {R J : Nat}
    (hR : 476 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range476Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range476Keys erdos1011PriceS9A4L9Range476Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range476
