import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange500Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 8, 4, 46⟩,
  ⟨500, 16, 8, 4, 46⟩,
  ⟨500, 20, 6, 6, 76⟩,
  ⟨500, 32, 8, 8, 48⟩,
  ⟨500, 36, 6, 8, 76⟩,
  ⟨500, 48, 6, 8, 76⟩,
  ⟨500, 52, 6, 8, 90⟩,
  ⟨500, 64, 8, 8, 48⟩,
  ⟨500, 68, 6, 8, 76⟩,
  ⟨500, 80, 6, 8, 76⟩,
  ⟨500, 84, 6, 8, 90⟩,
  ⟨500, 96, 6, 8, 76⟩,
  ⟨500, 100, 6, 8, 92⟩,
  ⟨500, 112, 6, 8, 92⟩,
  ⟨500, 116, 6, 10, 96⟩,
  ⟨500, 128, 8, 8, 48⟩,
  ⟨500, 132, 6, 8, 76⟩,
  ⟨500, 144, 6, 8, 76⟩,
  ⟨500, 148, 6, 8, 90⟩,
  ⟨500, 160, 6, 8, 76⟩,
  ⟨500, 164, 6, 8, 92⟩,
  ⟨500, 176, 6, 8, 92⟩,
  ⟨500, 180, 6, 10, 96⟩,
  ⟨500, 192, 6, 8, 76⟩,
  ⟨500, 196, 6, 8, 92⟩,
  ⟨500, 208, 6, 8, 92⟩,
  ⟨500, 212, 6, 10, 96⟩,
  ⟨500, 224, 4, 10, 92⟩,
  ⟨500, 228, 4, 10, 98⟩,
  ⟨500, 240, 4, 10, 98⟩,
  ⟨500, 244, 6, 10, 94⟩,
  ⟨500, 256, 8, 8, 48⟩,
  ⟨500, 260, 6, 8, 76⟩,
  ⟨500, 272, 6, 8, 76⟩,
  ⟨500, 276, 6, 8, 90⟩,
  ⟨500, 288, 6, 8, 76⟩,
  ⟨500, 292, 6, 8, 92⟩,
  ⟨500, 304, 6, 8, 92⟩,
  ⟨500, 308, 6, 10, 96⟩,
  ⟨500, 320, 6, 8, 76⟩,
  ⟨500, 324, 6, 8, 92⟩,
  ⟨500, 336, 6, 8, 92⟩,
  ⟨500, 340, 6, 10, 96⟩,
  ⟨500, 352, 4, 10, 92⟩,
  ⟨500, 356, 4, 10, 98⟩,
  ⟨500, 368, 4, 10, 98⟩,
  ⟨500, 372, 6, 10, 94⟩,
  ⟨500, 384, 6, 8, 76⟩,
  ⟨500, 388, 6, 8, 92⟩,
  ⟨500, 400, 6, 8, 92⟩,
  ⟨500, 404, 6, 10, 96⟩,
  ⟨500, 416, 4, 10, 92⟩,
  ⟨500, 420, 4, 10, 98⟩,
  ⟨500, 432, 4, 10, 98⟩,
  ⟨500, 436, 6, 10, 94⟩,
  ⟨500, 448, 4, 10, 92⟩,
  ⟨500, 452, 4, 10, 98⟩,
  ⟨500, 464, 4, 10, 98⟩,
  ⟨500, 468, 6, 10, 94⟩,
  ⟨500, 480, 2, 12, 86⟩,
  ⟨500, 484, 2, 12, 84⟩,
  ⟨500, 496, 2, 12, 84⟩,
  ⟨500, 500, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange500Keys : erdos1011PriceS10A7L5EdgeRange500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange500Domain 500 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange500Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange500Keys erdos1011PriceS10A7L5EdgeRange500Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange500
