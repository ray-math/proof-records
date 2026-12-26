import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange477Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange477Table : List Erdos1011PriceWitness := [
  ⟨477, 1, 4, 2, 38⟩,
  ⟨477, 4, 4, 2, 38⟩,
  ⟨477, 5, 4, 4, 60⟩,
  ⟨477, 8, 4, 4, 38⟩,
  ⟨477, 9, 4, 4, 60⟩,
  ⟨477, 16, 4, 4, 38⟩,
  ⟨477, 20, 4, 4, 60⟩,
  ⟨477, 64, 4, 4, 38⟩,
  ⟨477, 65, 4, 4, 60⟩,
  ⟨477, 68, 4, 4, 60⟩,
  ⟨477, 69, 4, 6, 76⟩,
  ⟨477, 72, 4, 6, 60⟩,
  ⟨477, 73, 4, 6, 76⟩,
  ⟨477, 80, 4, 6, 60⟩,
  ⟨477, 84, 4, 6, 76⟩,
  ⟨477, 128, 4, 4, 38⟩,
  ⟨477, 129, 4, 4, 60⟩,
  ⟨477, 132, 4, 4, 60⟩,
  ⟨477, 133, 4, 6, 76⟩,
  ⟨477, 136, 4, 6, 60⟩,
  ⟨477, 137, 4, 6, 76⟩,
  ⟨477, 144, 4, 6, 60⟩,
  ⟨477, 148, 4, 6, 76⟩,
  ⟨477, 192, 4, 6, 60⟩,
  ⟨477, 193, 4, 6, 76⟩,
  ⟨477, 196, 4, 6, 76⟩,
  ⟨477, 197, 4, 8, 88⟩,
  ⟨477, 200, 3, 8, 77⟩,
  ⟨477, 201, 3, 8, 87⟩,
  ⟨477, 208, 3, 8, 77⟩,
  ⟨477, 212, 3, 8, 87⟩,
  ⟨477, 256, 4, 4, 38⟩,
  ⟨477, 257, 4, 4, 60⟩,
  ⟨477, 260, 4, 4, 60⟩,
  ⟨477, 261, 4, 6, 76⟩,
  ⟨477, 264, 4, 6, 60⟩,
  ⟨477, 265, 4, 6, 76⟩,
  ⟨477, 272, 4, 6, 60⟩,
  ⟨477, 276, 4, 6, 76⟩,
  ⟨477, 320, 4, 6, 60⟩,
  ⟨477, 321, 4, 6, 76⟩,
  ⟨477, 324, 4, 6, 76⟩,
  ⟨477, 325, 4, 8, 88⟩,
  ⟨477, 328, 3, 8, 77⟩,
  ⟨477, 329, 3, 8, 87⟩,
  ⟨477, 336, 3, 8, 77⟩,
  ⟨477, 340, 3, 8, 87⟩,
  ⟨477, 384, 4, 6, 60⟩,
  ⟨477, 385, 4, 6, 76⟩,
  ⟨477, 388, 4, 6, 76⟩,
  ⟨477, 389, 4, 8, 88⟩,
  ⟨477, 392, 3, 8, 77⟩,
  ⟨477, 393, 3, 8, 87⟩,
  ⟨477, 400, 3, 8, 77⟩,
  ⟨477, 404, 3, 8, 87⟩,
  ⟨477, 448, 3, 8, 76⟩,
  ⟨477, 449, 2, 10, 84⟩,
  ⟨477, 452, 2, 10, 84⟩,
  ⟨477, 453, 2, 10, 88⟩,
  ⟨477, 456, 2, 10, 82⟩,
  ⟨477, 457, 2, 10, 86⟩,
  ⟨477, 464, 2, 10, 82⟩,
  ⟨477, 468, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange477Keys : erdos1011PriceS9A6L5EdgeRange477Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange477Domain 477 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange477Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange477Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange477 {R J : Nat}
    (hR : 477 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange477Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange477Keys erdos1011PriceS9A6L5EdgeRange477Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange477
