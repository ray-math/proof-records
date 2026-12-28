import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range476Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range476Table : List Erdos1011PriceWitness := [
  ⟨476, 4, 6, 4, 36⟩,
  ⟨476, 8, 4, 6, 36⟩,
  ⟨476, 16, 6, 4, 34⟩,
  ⟨476, 20, 4, 4, 56⟩,
  ⟨476, 64, 6, 2, 34⟩,
  ⟨476, 68, 4, 4, 54⟩,
  ⟨476, 72, 4, 6, 54⟩,
  ⟨476, 80, 4, 4, 56⟩,
  ⟨476, 84, 4, 6, 66⟩,
  ⟨476, 128, 4, 6, 36⟩,
  ⟨476, 132, 4, 6, 54⟩,
  ⟨476, 136, 4, 6, 54⟩,
  ⟨476, 144, 4, 6, 54⟩,
  ⟨476, 148, 4, 6, 66⟩,
  ⟨476, 192, 4, 6, 54⟩,
  ⟨476, 196, 4, 6, 64⟩,
  ⟨476, 200, 4, 6, 66⟩,
  ⟨476, 208, 4, 6, 66⟩,
  ⟨476, 212, 4, 6, 72⟩,
  ⟨476, 256, 4, 6, 36⟩,
  ⟨476, 260, 4, 6, 54⟩,
  ⟨476, 264, 4, 6, 54⟩,
  ⟨476, 272, 4, 6, 54⟩,
  ⟨476, 276, 4, 6, 66⟩,
  ⟨476, 320, 4, 6, 54⟩,
  ⟨476, 324, 4, 6, 64⟩,
  ⟨476, 328, 4, 6, 66⟩,
  ⟨476, 336, 4, 6, 66⟩,
  ⟨476, 340, 4, 6, 72⟩,
  ⟨476, 384, 4, 6, 54⟩,
  ⟨476, 388, 3, 8, 65⟩,
  ⟨476, 392, 3, 8, 63⟩,
  ⟨476, 400, 3, 8, 66⟩,
  ⟨476, 404, 2, 8, 70⟩,
  ⟨476, 448, 4, 6, 66⟩,
  ⟨476, 452, 2, 8, 68⟩,
  ⟨476, 456, 2, 8, 68⟩,
  ⟨476, 464, 2, 8, 72⟩,
  ⟨476, 468, 2, 8, 72⟩]

theorem erdos1011PriceS9A5L7Range476Keys : erdos1011PriceS9A5L7Range476Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range476Domain 476 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range476Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range476Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range476 {R J : Nat}
    (hR : 476 ≤ R ∧ R < 477) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range476Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range476Keys erdos1011PriceS9A5L7Range476Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range476
