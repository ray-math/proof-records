import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange476Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange476Table : List Erdos1011PriceWitness := [
  ⟨476, 4, 8, 6, 48⟩,
  ⟨476, 8, 6, 8, 48⟩,
  ⟨476, 16, 8, 6, 46⟩,
  ⟨476, 20, 6, 6, 76⟩,
  ⟨476, 64, 8, 4, 46⟩,
  ⟨476, 68, 6, 6, 74⟩,
  ⟨476, 72, 6, 8, 74⟩,
  ⟨476, 80, 6, 6, 76⟩,
  ⟨476, 84, 6, 8, 90⟩,
  ⟨476, 128, 6, 8, 48⟩,
  ⟨476, 132, 6, 8, 74⟩,
  ⟨476, 136, 6, 8, 74⟩,
  ⟨476, 144, 6, 8, 74⟩,
  ⟨476, 148, 6, 8, 90⟩,
  ⟨476, 192, 6, 8, 74⟩,
  ⟨476, 196, 6, 8, 88⟩,
  ⟨476, 200, 6, 8, 90⟩,
  ⟨476, 208, 6, 8, 90⟩,
  ⟨476, 212, 6, 8, 96⟩,
  ⟨476, 256, 6, 8, 48⟩,
  ⟨476, 260, 6, 8, 74⟩,
  ⟨476, 264, 6, 8, 74⟩,
  ⟨476, 272, 6, 8, 74⟩,
  ⟨476, 276, 6, 8, 90⟩,
  ⟨476, 320, 6, 8, 74⟩,
  ⟨476, 324, 6, 8, 88⟩,
  ⟨476, 328, 6, 8, 90⟩,
  ⟨476, 336, 6, 8, 90⟩,
  ⟨476, 340, 6, 8, 96⟩,
  ⟨476, 384, 6, 8, 74⟩,
  ⟨476, 388, 6, 10, 90⟩,
  ⟨476, 392, 4, 10, 86⟩,
  ⟨476, 400, 6, 10, 90⟩,
  ⟨476, 404, 4, 10, 96⟩,
  ⟨476, 448, 6, 8, 90⟩,
  ⟨476, 452, 6, 10, 94⟩,
  ⟨476, 456, 4, 10, 92⟩,
  ⟨476, 464, 6, 10, 96⟩,
  ⟨476, 468, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange476Keys : erdos1011PriceS10A6L7EdgeRange476Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange476Domain 476 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange476Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange476Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange476 {R J : Nat}
    (hR : 476 ≤ R ∧ R < 477) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange476Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange476Keys erdos1011PriceS10A6L7EdgeRange476Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange476
