import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange478Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange478Table : List Erdos1011PriceWitness := [
  ⟨478, 2, 6, 4, 50⟩,
  ⟨478, 4, 6, 6, 50⟩,
  ⟨478, 8, 6, 6, 50⟩,
  ⟨478, 10, 6, 6, 82⟩,
  ⟨478, 16, 6, 4, 50⟩,
  ⟨478, 18, 6, 6, 80⟩,
  ⟨478, 20, 6, 6, 82⟩,
  ⟨478, 64, 6, 2, 48⟩,
  ⟨478, 66, 6, 4, 80⟩,
  ⟨478, 68, 6, 6, 80⟩,
  ⟨478, 72, 6, 6, 80⟩,
  ⟨478, 74, 6, 6, 102⟩,
  ⟨478, 80, 6, 4, 80⟩,
  ⟨478, 82, 6, 6, 100⟩,
  ⟨478, 84, 6, 6, 102⟩,
  ⟨478, 128, 6, 6, 50⟩,
  ⟨478, 130, 6, 6, 82⟩,
  ⟨478, 132, 5, 8, 82⟩,
  ⟨478, 136, 5, 8, 82⟩,
  ⟨478, 138, 4, 8, 100⟩,
  ⟨478, 144, 6, 6, 82⟩,
  ⟨478, 146, 5, 8, 102⟩,
  ⟨478, 148, 4, 8, 100⟩,
  ⟨478, 192, 6, 6, 80⟩,
  ⟨478, 194, 6, 6, 102⟩,
  ⟨478, 196, 4, 8, 100⟩,
  ⟨478, 200, 4, 8, 100⟩,
  ⟨478, 202, 4, 8, 110⟩,
  ⟨478, 208, 6, 6, 102⟩,
  ⟨478, 210, 5, 8, 112⟩,
  ⟨478, 212, 4, 8, 110⟩,
  ⟨478, 256, 6, 6, 50⟩,
  ⟨478, 258, 6, 6, 82⟩,
  ⟨478, 260, 5, 8, 82⟩,
  ⟨478, 264, 5, 8, 82⟩,
  ⟨478, 266, 4, 8, 100⟩,
  ⟨478, 272, 6, 6, 82⟩,
  ⟨478, 274, 5, 8, 102⟩,
  ⟨478, 276, 4, 8, 100⟩,
  ⟨478, 320, 6, 6, 80⟩,
  ⟨478, 322, 6, 6, 102⟩,
  ⟨478, 324, 4, 8, 100⟩,
  ⟨478, 328, 4, 8, 100⟩,
  ⟨478, 330, 4, 8, 110⟩,
  ⟨478, 336, 6, 6, 102⟩,
  ⟨478, 338, 5, 8, 112⟩,
  ⟨478, 340, 4, 8, 110⟩,
  ⟨478, 384, 4, 8, 82⟩,
  ⟨478, 386, 4, 8, 98⟩,
  ⟨478, 388, 4, 10, 94⟩,
  ⟨478, 392, 4, 10, 94⟩,
  ⟨478, 394, 4, 10, 104⟩,
  ⟨478, 400, 4, 8, 98⟩,
  ⟨478, 402, 4, 8, 108⟩,
  ⟨478, 404, 4, 10, 104⟩,
  ⟨478, 448, 4, 8, 98⟩,
  ⟨478, 450, 4, 8, 108⟩,
  ⟨478, 452, 4, 10, 104⟩,
  ⟨478, 456, 4, 10, 104⟩,
  ⟨478, 458, 4, 10, 108⟩,
  ⟨478, 464, 4, 8, 108⟩,
  ⟨478, 466, 4, 10, 112⟩,
  ⟨478, 468, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange478Keys : erdos1011PriceS10A6L7EdgeRange478Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange478Domain 478 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange478Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange478Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange478 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 479) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange478Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange478Keys erdos1011PriceS10A6L7EdgeRange478Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange478
