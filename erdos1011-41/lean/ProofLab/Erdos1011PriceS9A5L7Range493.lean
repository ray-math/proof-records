import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range493Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range493Table : List Erdos1011PriceWitness := [
  ⟨493, 1, 4, 2, 34⟩,
  ⟨493, 4, 4, 2, 34⟩,
  ⟨493, 5, 4, 4, 56⟩,
  ⟨493, 8, 4, 2, 34⟩,
  ⟨493, 9, 4, 4, 54⟩,
  ⟨493, 32, 4, 2, 34⟩,
  ⟨493, 33, 4, 4, 54⟩,
  ⟨493, 36, 4, 4, 54⟩,
  ⟨493, 37, 4, 4, 70⟩,
  ⟨493, 40, 4, 4, 56⟩,
  ⟨493, 41, 4, 4, 70⟩,
  ⟨493, 64, 4, 4, 34⟩,
  ⟨493, 68, 4, 4, 56⟩,
  ⟨493, 72, 4, 4, 56⟩,
  ⟨493, 128, 4, 4, 34⟩,
  ⟨493, 129, 4, 4, 56⟩,
  ⟨493, 132, 4, 4, 56⟩,
  ⟨493, 133, 3, 6, 71⟩,
  ⟨493, 136, 4, 4, 56⟩,
  ⟨493, 137, 3, 6, 68⟩,
  ⟨493, 160, 4, 4, 56⟩,
  ⟨493, 161, 3, 6, 68⟩,
  ⟨493, 164, 3, 6, 68⟩,
  ⟨493, 165, 3, 6, 79⟩,
  ⟨493, 168, 3, 6, 71⟩,
  ⟨493, 169, 3, 6, 79⟩,
  ⟨493, 192, 3, 6, 54⟩,
  ⟨493, 196, 3, 7, 67⟩,
  ⟨493, 200, 3, 7, 67⟩,
  ⟨493, 256, 4, 4, 34⟩,
  ⟨493, 257, 4, 4, 56⟩,
  ⟨493, 260, 4, 4, 56⟩,
  ⟨493, 261, 3, 6, 71⟩,
  ⟨493, 264, 4, 4, 56⟩,
  ⟨493, 265, 3, 6, 68⟩,
  ⟨493, 288, 4, 4, 56⟩,
  ⟨493, 289, 3, 6, 68⟩,
  ⟨493, 292, 3, 6, 68⟩,
  ⟨493, 293, 3, 6, 79⟩,
  ⟨493, 296, 3, 6, 71⟩,
  ⟨493, 297, 3, 6, 79⟩,
  ⟨493, 320, 3, 6, 54⟩,
  ⟨493, 324, 3, 7, 67⟩,
  ⟨493, 328, 3, 7, 67⟩,
  ⟨493, 384, 3, 6, 54⟩,
  ⟨493, 385, 3, 7, 67⟩,
  ⟨493, 388, 2, 8, 66⟩,
  ⟨493, 389, 2, 8, 74⟩,
  ⟨493, 392, 2, 8, 66⟩,
  ⟨493, 393, 2, 8, 70⟩,
  ⟨493, 416, 3, 7, 67⟩,
  ⟨493, 417, 2, 8, 72⟩,
  ⟨493, 420, 2, 8, 70⟩,
  ⟨493, 421, 2, 8, 76⟩,
  ⟨493, 424, 2, 8, 74⟩,
  ⟨493, 425, 2, 8, 76⟩,
  ⟨493, 448, 2, 8, 62⟩,
  ⟨493, 452, 2, 8, 68⟩,
  ⟨493, 456, 2, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range493Keys : erdos1011PriceS9A5L7Range493Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range493Domain 493 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range493Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range493Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range493 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range493Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range493Keys erdos1011PriceS9A5L7Range493Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range493
