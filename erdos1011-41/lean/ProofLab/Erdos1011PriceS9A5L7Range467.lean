import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range467Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range467Table : List Erdos1011PriceWitness := [
  ⟨467, 1, 4, 6, 36⟩,
  ⟨467, 2, 6, 4, 36⟩,
  ⟨467, 16, 6, 2, 34⟩,
  ⟨467, 17, 4, 6, 54⟩,
  ⟨467, 18, 4, 4, 54⟩,
  ⟨467, 64, 6, 4, 34⟩,
  ⟨467, 66, 4, 4, 56⟩,
  ⟨467, 80, 4, 4, 56⟩,
  ⟨467, 82, 4, 6, 66⟩,
  ⟨467, 128, 4, 6, 36⟩,
  ⟨467, 129, 4, 6, 54⟩,
  ⟨467, 130, 4, 6, 54⟩,
  ⟨467, 144, 4, 6, 54⟩,
  ⟨467, 145, 4, 6, 66⟩,
  ⟨467, 146, 4, 6, 64⟩,
  ⟨467, 192, 4, 6, 54⟩,
  ⟨467, 194, 4, 6, 66⟩,
  ⟨467, 208, 4, 6, 66⟩,
  ⟨467, 210, 4, 6, 72⟩,
  ⟨467, 256, 4, 6, 36⟩,
  ⟨467, 257, 4, 6, 54⟩,
  ⟨467, 258, 4, 6, 54⟩,
  ⟨467, 272, 4, 6, 54⟩,
  ⟨467, 273, 4, 6, 66⟩,
  ⟨467, 274, 4, 6, 64⟩,
  ⟨467, 320, 4, 6, 54⟩,
  ⟨467, 322, 4, 6, 66⟩,
  ⟨467, 336, 4, 6, 66⟩,
  ⟨467, 338, 4, 6, 72⟩,
  ⟨467, 384, 4, 6, 54⟩,
  ⟨467, 385, 3, 8, 63⟩,
  ⟨467, 386, 3, 8, 65⟩,
  ⟨467, 400, 4, 6, 66⟩,
  ⟨467, 401, 2, 8, 68⟩,
  ⟨467, 402, 2, 8, 68⟩,
  ⟨467, 448, 3, 8, 66⟩,
  ⟨467, 450, 2, 8, 70⟩,
  ⟨467, 464, 2, 8, 72⟩,
  ⟨467, 466, 2, 8, 72⟩,
  ⟨468, 4, 6, 4, 38⟩,
  ⟨468, 16, 6, 4, 36⟩,
  ⟨468, 20, 6, 4, 56⟩,
  ⟨468, 64, 6, 4, 38⟩,
  ⟨468, 68, 6, 4, 56⟩,
  ⟨468, 80, 6, 4, 56⟩,
  ⟨468, 84, 6, 6, 62⟩,
  ⟨468, 128, 6, 8, 36⟩,
  ⟨468, 132, 6, 8, 56⟩,
  ⟨468, 144, 6, 6, 56⟩,
  ⟨468, 148, 6, 8, 64⟩,
  ⟨468, 192, 6, 8, 56⟩,
  ⟨468, 196, 6, 8, 64⟩,
  ⟨468, 208, 6, 8, 64⟩,
  ⟨468, 212, 6, 8, 60⟩,
  ⟨468, 256, 6, 8, 36⟩,
  ⟨468, 260, 6, 8, 56⟩,
  ⟨468, 272, 6, 6, 56⟩,
  ⟨468, 276, 6, 8, 64⟩,
  ⟨468, 320, 6, 8, 56⟩,
  ⟨468, 324, 6, 8, 64⟩,
  ⟨468, 336, 6, 8, 64⟩,
  ⟨468, 340, 6, 8, 60⟩,
  ⟨468, 384, 4, 8, 48⟩,
  ⟨468, 388, 3, 8, 55⟩,
  ⟨468, 400, 2, 8, 56⟩,
  ⟨468, 404, 0, 10, 56⟩,
  ⟨468, 448, 3, 8, 55⟩,
  ⟨468, 452, 0, 10, 50⟩,
  ⟨468, 464, 0, 10, 56⟩,
  ⟨468, 468, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L7Range467Keys : erdos1011PriceS9A5L7Range467Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range467Domain 467 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range467Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range467Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range467 {R J : Nat}
    (hR : 467 ≤ R ∧ R < 469) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range467Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range467Keys erdos1011PriceS9A5L7Range467Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range467
