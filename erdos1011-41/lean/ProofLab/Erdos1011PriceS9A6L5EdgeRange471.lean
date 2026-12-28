import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange471Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange471Table : List Erdos1011PriceWitness := [
  ⟨471, 1, 4, 4, 38⟩,
  ⟨471, 2, 4, 4, 38⟩,
  ⟨471, 4, 4, 2, 38⟩,
  ⟨471, 5, 4, 4, 60⟩,
  ⟨471, 16, 4, 2, 38⟩,
  ⟨471, 18, 4, 4, 60⟩,
  ⟨471, 20, 4, 4, 60⟩,
  ⟨471, 64, 4, 4, 38⟩,
  ⟨471, 65, 4, 6, 60⟩,
  ⟨471, 66, 4, 6, 60⟩,
  ⟨471, 68, 4, 4, 60⟩,
  ⟨471, 69, 4, 6, 76⟩,
  ⟨471, 80, 4, 4, 60⟩,
  ⟨471, 82, 4, 6, 76⟩,
  ⟨471, 84, 4, 6, 76⟩,
  ⟨471, 128, 4, 4, 38⟩,
  ⟨471, 129, 4, 6, 60⟩,
  ⟨471, 130, 4, 6, 60⟩,
  ⟨471, 132, 4, 4, 60⟩,
  ⟨471, 133, 4, 6, 76⟩,
  ⟨471, 144, 4, 4, 60⟩,
  ⟨471, 146, 4, 6, 76⟩,
  ⟨471, 148, 4, 6, 76⟩,
  ⟨471, 192, 4, 6, 60⟩,
  ⟨471, 193, 3, 8, 77⟩,
  ⟨471, 194, 3, 8, 77⟩,
  ⟨471, 196, 4, 6, 76⟩,
  ⟨471, 197, 3, 8, 87⟩,
  ⟨471, 208, 4, 6, 76⟩,
  ⟨471, 210, 3, 8, 87⟩,
  ⟨471, 212, 4, 8, 88⟩,
  ⟨471, 256, 4, 4, 38⟩,
  ⟨471, 257, 4, 6, 60⟩,
  ⟨471, 258, 4, 6, 60⟩,
  ⟨471, 260, 4, 4, 60⟩,
  ⟨471, 261, 4, 6, 76⟩,
  ⟨471, 272, 4, 4, 60⟩,
  ⟨471, 274, 4, 6, 76⟩,
  ⟨471, 276, 4, 6, 76⟩,
  ⟨471, 320, 4, 6, 60⟩,
  ⟨471, 321, 3, 8, 77⟩,
  ⟨471, 322, 3, 8, 77⟩,
  ⟨471, 324, 4, 6, 76⟩,
  ⟨471, 325, 3, 8, 87⟩,
  ⟨471, 336, 4, 6, 76⟩,
  ⟨471, 338, 3, 8, 87⟩,
  ⟨471, 340, 4, 8, 88⟩,
  ⟨471, 384, 4, 6, 60⟩,
  ⟨471, 385, 3, 8, 77⟩,
  ⟨471, 386, 3, 8, 77⟩,
  ⟨471, 388, 4, 6, 76⟩,
  ⟨471, 389, 3, 8, 87⟩,
  ⟨471, 400, 4, 6, 76⟩,
  ⟨471, 402, 3, 8, 87⟩,
  ⟨471, 404, 4, 8, 88⟩,
  ⟨471, 448, 3, 8, 76⟩,
  ⟨471, 449, 2, 10, 82⟩,
  ⟨471, 450, 2, 10, 82⟩,
  ⟨471, 452, 2, 10, 84⟩,
  ⟨471, 453, 2, 10, 86⟩,
  ⟨471, 464, 2, 10, 84⟩,
  ⟨471, 466, 2, 10, 86⟩,
  ⟨471, 468, 2, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange471Keys : erdos1011PriceS9A6L5EdgeRange471Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange471Domain 471 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange471Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange471Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange471 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 472) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange471Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange471Keys erdos1011PriceS9A6L5EdgeRange471Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange471
