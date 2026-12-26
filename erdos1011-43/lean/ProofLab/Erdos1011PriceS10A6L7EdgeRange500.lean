import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange500Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 8, 4, 46⟩,
  ⟨500, 16, 8, 6, 46⟩,
  ⟨500, 20, 6, 6, 76⟩,
  ⟨500, 32, 6, 8, 48⟩,
  ⟨500, 36, 6, 8, 74⟩,
  ⟨500, 64, 8, 6, 48⟩,
  ⟨500, 68, 6, 6, 74⟩,
  ⟨500, 80, 6, 6, 76⟩,
  ⟨500, 84, 6, 8, 90⟩,
  ⟨500, 128, 6, 8, 48⟩,
  ⟨500, 132, 6, 8, 74⟩,
  ⟨500, 144, 6, 8, 74⟩,
  ⟨500, 148, 6, 8, 90⟩,
  ⟨500, 160, 6, 8, 74⟩,
  ⟨500, 164, 6, 8, 90⟩,
  ⟨500, 192, 6, 8, 74⟩,
  ⟨500, 196, 6, 8, 88⟩,
  ⟨500, 208, 6, 8, 90⟩,
  ⟨500, 212, 6, 8, 96⟩,
  ⟨500, 256, 6, 8, 48⟩,
  ⟨500, 260, 6, 8, 74⟩,
  ⟨500, 272, 6, 8, 74⟩,
  ⟨500, 276, 6, 8, 90⟩,
  ⟨500, 288, 6, 8, 74⟩,
  ⟨500, 292, 6, 8, 90⟩,
  ⟨500, 320, 6, 8, 74⟩,
  ⟨500, 324, 6, 8, 88⟩,
  ⟨500, 336, 6, 8, 90⟩,
  ⟨500, 340, 6, 8, 96⟩,
  ⟨500, 384, 6, 8, 74⟩,
  ⟨500, 388, 6, 8, 90⟩,
  ⟨500, 400, 6, 10, 90⟩,
  ⟨500, 404, 6, 10, 96⟩,
  ⟨500, 416, 4, 10, 86⟩,
  ⟨500, 420, 4, 10, 92⟩,
  ⟨500, 448, 6, 10, 90⟩,
  ⟨500, 452, 6, 10, 94⟩,
  ⟨500, 464, 4, 10, 96⟩,
  ⟨500, 468, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange500Keys : erdos1011PriceS10A6L7EdgeRange500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange500Domain 500 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange500Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange500Keys erdos1011PriceS10A6L7EdgeRange500Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange500
