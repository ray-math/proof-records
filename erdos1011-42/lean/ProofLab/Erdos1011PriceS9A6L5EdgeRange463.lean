import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange463Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange463Table : List Erdos1011PriceWitness := [
  ⟨463, 1, 4, 2, 38⟩,
  ⟨463, 2, 4, 4, 38⟩,
  ⟨463, 4, 4, 4, 38⟩,
  ⟨463, 5, 4, 4, 60⟩,
  ⟨463, 8, 4, 2, 38⟩,
  ⟨463, 9, 4, 4, 60⟩,
  ⟨463, 10, 4, 4, 60⟩,
  ⟨463, 64, 4, 4, 38⟩,
  ⟨463, 65, 4, 4, 60⟩,
  ⟨463, 66, 4, 6, 60⟩,
  ⟨463, 68, 4, 6, 60⟩,
  ⟨463, 69, 4, 6, 76⟩,
  ⟨463, 72, 4, 4, 60⟩,
  ⟨463, 73, 4, 6, 76⟩,
  ⟨463, 74, 4, 6, 76⟩,
  ⟨463, 128, 4, 4, 38⟩,
  ⟨463, 129, 4, 4, 60⟩,
  ⟨463, 130, 4, 6, 60⟩,
  ⟨463, 132, 4, 6, 60⟩,
  ⟨463, 133, 4, 6, 76⟩,
  ⟨463, 136, 4, 4, 60⟩,
  ⟨463, 137, 4, 6, 76⟩,
  ⟨463, 138, 4, 6, 76⟩,
  ⟨463, 192, 4, 6, 60⟩,
  ⟨463, 193, 4, 6, 76⟩,
  ⟨463, 194, 3, 8, 77⟩,
  ⟨463, 196, 3, 8, 77⟩,
  ⟨463, 197, 3, 8, 87⟩,
  ⟨463, 200, 4, 6, 76⟩,
  ⟨463, 201, 4, 8, 88⟩,
  ⟨463, 202, 3, 8, 87⟩,
  ⟨463, 256, 4, 4, 38⟩,
  ⟨463, 257, 4, 4, 60⟩,
  ⟨463, 258, 4, 6, 60⟩,
  ⟨463, 260, 4, 6, 60⟩,
  ⟨463, 261, 4, 6, 76⟩,
  ⟨463, 264, 4, 4, 60⟩,
  ⟨463, 265, 4, 6, 76⟩,
  ⟨463, 266, 4, 6, 76⟩,
  ⟨463, 320, 4, 6, 60⟩,
  ⟨463, 321, 4, 6, 76⟩,
  ⟨463, 322, 3, 8, 77⟩,
  ⟨463, 324, 3, 8, 77⟩,
  ⟨463, 325, 3, 8, 87⟩,
  ⟨463, 328, 4, 6, 76⟩,
  ⟨463, 329, 4, 8, 88⟩,
  ⟨463, 330, 3, 8, 87⟩,
  ⟨463, 384, 4, 6, 60⟩,
  ⟨463, 385, 4, 6, 76⟩,
  ⟨463, 386, 3, 8, 77⟩,
  ⟨463, 388, 3, 8, 77⟩,
  ⟨463, 389, 3, 8, 87⟩,
  ⟨463, 392, 4, 6, 76⟩,
  ⟨463, 393, 4, 8, 88⟩,
  ⟨463, 394, 3, 8, 87⟩,
  ⟨463, 448, 3, 8, 76⟩,
  ⟨463, 449, 2, 10, 84⟩,
  ⟨463, 450, 2, 10, 82⟩,
  ⟨463, 452, 2, 10, 82⟩,
  ⟨463, 453, 2, 10, 86⟩,
  ⟨463, 456, 2, 10, 84⟩,
  ⟨463, 457, 2, 10, 88⟩,
  ⟨463, 458, 2, 10, 86⟩,
  ⟨464, 16, 8, 6, 30⟩,
  ⟨464, 64, 8, 8, 32⟩,
  ⟨464, 80, 8, 8, 48⟩,
  ⟨464, 128, 8, 8, 32⟩,
  ⟨464, 144, 8, 8, 48⟩,
  ⟨464, 192, 6, 10, 50⟩,
  ⟨464, 208, 6, 10, 54⟩,
  ⟨464, 256, 8, 8, 32⟩,
  ⟨464, 272, 8, 8, 48⟩,
  ⟨464, 320, 6, 10, 50⟩,
  ⟨464, 336, 6, 10, 54⟩,
  ⟨464, 384, 6, 10, 50⟩,
  ⟨464, 400, 6, 10, 54⟩,
  ⟨464, 448, 4, 10, 52⟩,
  ⟨464, 464, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange463Keys : erdos1011PriceS9A6L5EdgeRange463Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange463Domain 463 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange463Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange463Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange463 {R J : Nat}
    (hR : 463 ≤ R ∧ R < 465) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange463Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange463Keys erdos1011PriceS9A6L5EdgeRange463Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange463
