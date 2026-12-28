import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range477Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range477Table : List Erdos1011PriceWitness := [
  ⟨477, 1, 4, 2, 34⟩,
  ⟨477, 4, 4, 2, 34⟩,
  ⟨477, 5, 4, 4, 56⟩,
  ⟨477, 8, 4, 4, 34⟩,
  ⟨477, 9, 4, 4, 56⟩,
  ⟨477, 16, 4, 2, 34⟩,
  ⟨477, 17, 4, 4, 54⟩,
  ⟨477, 20, 4, 4, 54⟩,
  ⟨477, 21, 4, 4, 70⟩,
  ⟨477, 64, 4, 2, 34⟩,
  ⟨477, 68, 4, 4, 54⟩,
  ⟨477, 72, 4, 4, 56⟩,
  ⟨477, 80, 4, 4, 56⟩,
  ⟨477, 84, 4, 4, 70⟩,
  ⟨477, 128, 4, 4, 34⟩,
  ⟨477, 129, 4, 4, 56⟩,
  ⟨477, 132, 4, 4, 56⟩,
  ⟨477, 133, 3, 6, 71⟩,
  ⟨477, 136, 3, 6, 54⟩,
  ⟨477, 137, 3, 7, 67⟩,
  ⟨477, 144, 4, 4, 56⟩,
  ⟨477, 145, 3, 6, 68⟩,
  ⟨477, 148, 3, 6, 68⟩,
  ⟨477, 149, 3, 6, 79⟩,
  ⟨477, 192, 4, 4, 56⟩,
  ⟨477, 196, 3, 6, 68⟩,
  ⟨477, 200, 3, 7, 67⟩,
  ⟨477, 208, 3, 6, 71⟩,
  ⟨477, 212, 3, 6, 79⟩,
  ⟨477, 256, 4, 4, 34⟩,
  ⟨477, 257, 4, 4, 56⟩,
  ⟨477, 260, 4, 4, 56⟩,
  ⟨477, 261, 3, 6, 71⟩,
  ⟨477, 264, 3, 6, 54⟩,
  ⟨477, 265, 3, 7, 67⟩,
  ⟨477, 272, 4, 4, 56⟩,
  ⟨477, 273, 3, 6, 68⟩,
  ⟨477, 276, 3, 6, 68⟩,
  ⟨477, 277, 3, 6, 79⟩,
  ⟨477, 320, 4, 4, 56⟩,
  ⟨477, 324, 3, 6, 68⟩,
  ⟨477, 328, 3, 7, 67⟩,
  ⟨477, 336, 3, 6, 71⟩,
  ⟨477, 340, 3, 6, 79⟩,
  ⟨477, 384, 3, 6, 54⟩,
  ⟨477, 385, 2, 8, 66⟩,
  ⟨477, 388, 3, 7, 67⟩,
  ⟨477, 389, 2, 8, 74⟩,
  ⟨477, 392, 2, 8, 62⟩,
  ⟨477, 393, 2, 8, 68⟩,
  ⟨477, 400, 3, 7, 67⟩,
  ⟨477, 401, 2, 8, 70⟩,
  ⟨477, 404, 2, 8, 72⟩,
  ⟨477, 405, 2, 8, 76⟩,
  ⟨477, 448, 2, 8, 66⟩,
  ⟨477, 452, 2, 8, 70⟩,
  ⟨477, 456, 2, 8, 68⟩,
  ⟨477, 464, 2, 8, 74⟩,
  ⟨477, 468, 2, 8, 76⟩]

theorem erdos1011PriceS9A5L7Range477Keys : erdos1011PriceS9A5L7Range477Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range477Domain 477 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range477Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range477Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range477 {R J : Nat}
    (hR : 477 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range477Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range477Keys erdos1011PriceS9A5L7Range477Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range477
