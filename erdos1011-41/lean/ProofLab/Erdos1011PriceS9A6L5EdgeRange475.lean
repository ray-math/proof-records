import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange475Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange475Table : List Erdos1011PriceWitness := [
  ⟨475, 1, 4, 4, 38⟩,
  ⟨475, 2, 4, 2, 38⟩,
  ⟨475, 8, 4, 2, 38⟩,
  ⟨475, 9, 4, 4, 60⟩,
  ⟨475, 10, 4, 4, 60⟩,
  ⟨475, 16, 4, 4, 38⟩,
  ⟨475, 18, 4, 4, 60⟩,
  ⟨475, 64, 4, 4, 38⟩,
  ⟨475, 65, 4, 6, 60⟩,
  ⟨475, 66, 4, 4, 60⟩,
  ⟨475, 72, 4, 4, 60⟩,
  ⟨475, 73, 4, 6, 76⟩,
  ⟨475, 74, 4, 6, 76⟩,
  ⟨475, 80, 4, 6, 60⟩,
  ⟨475, 82, 4, 6, 76⟩,
  ⟨475, 128, 4, 4, 38⟩,
  ⟨475, 129, 4, 6, 60⟩,
  ⟨475, 130, 4, 4, 60⟩,
  ⟨475, 136, 4, 4, 60⟩,
  ⟨475, 137, 4, 6, 76⟩,
  ⟨475, 138, 4, 6, 76⟩,
  ⟨475, 144, 4, 6, 60⟩,
  ⟨475, 146, 4, 6, 76⟩,
  ⟨475, 192, 4, 6, 60⟩,
  ⟨475, 193, 3, 8, 77⟩,
  ⟨475, 194, 4, 6, 76⟩,
  ⟨475, 200, 4, 6, 76⟩,
  ⟨475, 201, 3, 8, 87⟩,
  ⟨475, 202, 4, 8, 88⟩,
  ⟨475, 208, 3, 8, 77⟩,
  ⟨475, 210, 3, 8, 87⟩,
  ⟨475, 256, 4, 4, 38⟩,
  ⟨475, 257, 4, 6, 60⟩,
  ⟨475, 258, 4, 4, 60⟩,
  ⟨475, 264, 4, 4, 60⟩,
  ⟨475, 265, 4, 6, 76⟩,
  ⟨475, 266, 4, 6, 76⟩,
  ⟨475, 272, 4, 6, 60⟩,
  ⟨475, 274, 4, 6, 76⟩,
  ⟨475, 320, 4, 6, 60⟩,
  ⟨475, 321, 3, 8, 77⟩,
  ⟨475, 322, 4, 6, 76⟩,
  ⟨475, 328, 4, 6, 76⟩,
  ⟨475, 329, 3, 8, 87⟩,
  ⟨475, 330, 4, 8, 88⟩,
  ⟨475, 336, 3, 8, 77⟩,
  ⟨475, 338, 3, 8, 87⟩,
  ⟨475, 384, 4, 6, 60⟩,
  ⟨475, 385, 3, 8, 77⟩,
  ⟨475, 386, 4, 6, 76⟩,
  ⟨475, 392, 4, 6, 76⟩,
  ⟨475, 393, 3, 8, 87⟩,
  ⟨475, 394, 4, 8, 88⟩,
  ⟨475, 400, 3, 8, 77⟩,
  ⟨475, 402, 3, 8, 87⟩,
  ⟨475, 448, 3, 8, 76⟩,
  ⟨475, 449, 2, 10, 82⟩,
  ⟨475, 450, 2, 10, 84⟩,
  ⟨475, 456, 2, 10, 84⟩,
  ⟨475, 457, 2, 10, 86⟩,
  ⟨475, 458, 2, 10, 88⟩,
  ⟨475, 464, 2, 10, 82⟩,
  ⟨475, 466, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange475Keys : erdos1011PriceS9A6L5EdgeRange475Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange475Domain 475 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange475Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange475Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange475 {R J : Nat}
    (hR : 475 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange475Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange475Keys erdos1011PriceS9A6L5EdgeRange475Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange475
