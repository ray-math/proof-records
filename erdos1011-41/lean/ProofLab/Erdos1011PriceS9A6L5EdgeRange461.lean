import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange461Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 6, 2, 40⟩,
  ⟨461, 4, 6, 4, 42⟩,
  ⟨461, 5, 6, 4, 66⟩,
  ⟨461, 8, 6, 4, 42⟩,
  ⟨461, 9, 6, 4, 66⟩,
  ⟨461, 64, 6, 6, 42⟩,
  ⟨461, 65, 6, 6, 66⟩,
  ⟨461, 68, 6, 6, 68⟩,
  ⟨461, 69, 5, 6, 82⟩,
  ⟨461, 72, 6, 6, 68⟩,
  ⟨461, 73, 5, 6, 82⟩,
  ⟨461, 128, 6, 6, 42⟩,
  ⟨461, 129, 6, 6, 66⟩,
  ⟨461, 132, 6, 6, 68⟩,
  ⟨461, 133, 5, 6, 82⟩,
  ⟨461, 136, 6, 6, 68⟩,
  ⟨461, 137, 5, 6, 82⟩,
  ⟨461, 192, 4, 8, 64⟩,
  ⟨461, 193, 4, 8, 76⟩,
  ⟨461, 196, 4, 8, 76⟩,
  ⟨461, 197, 4, 8, 82⟩,
  ⟨461, 200, 4, 8, 76⟩,
  ⟨461, 201, 4, 8, 82⟩,
  ⟨461, 256, 6, 6, 42⟩,
  ⟨461, 257, 6, 6, 66⟩,
  ⟨461, 260, 6, 6, 68⟩,
  ⟨461, 261, 5, 6, 82⟩,
  ⟨461, 264, 6, 6, 68⟩,
  ⟨461, 265, 5, 6, 82⟩,
  ⟨461, 320, 4, 8, 64⟩,
  ⟨461, 321, 4, 8, 76⟩,
  ⟨461, 324, 4, 8, 76⟩,
  ⟨461, 325, 4, 8, 82⟩,
  ⟨461, 328, 4, 8, 76⟩,
  ⟨461, 329, 4, 8, 82⟩,
  ⟨461, 384, 4, 8, 64⟩,
  ⟨461, 385, 4, 8, 76⟩,
  ⟨461, 388, 4, 8, 76⟩,
  ⟨461, 389, 4, 8, 82⟩,
  ⟨461, 392, 4, 8, 76⟩,
  ⟨461, 393, 4, 8, 82⟩,
  ⟨461, 448, 3, 10, 70⟩,
  ⟨461, 449, 2, 10, 74⟩,
  ⟨461, 452, 2, 10, 72⟩,
  ⟨461, 453, 2, 10, 74⟩,
  ⟨461, 456, 2, 10, 72⟩,
  ⟨461, 457, 2, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange461Keys : erdos1011PriceS9A6L5EdgeRange461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange461Domain 461 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange461Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 462) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange461Keys erdos1011PriceS9A6L5EdgeRange461Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange461
