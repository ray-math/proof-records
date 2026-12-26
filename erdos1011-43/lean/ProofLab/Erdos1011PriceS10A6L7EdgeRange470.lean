import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange470Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange470Table : List Erdos1011PriceWitness := [
  ⟨470, 2, 8, 6, 52⟩,
  ⟨470, 4, 8, 6, 52⟩,
  ⟨470, 16, 8, 4, 50⟩,
  ⟨470, 18, 8, 6, 82⟩,
  ⟨470, 20, 8, 6, 84⟩,
  ⟨470, 64, 8, 4, 50⟩,
  ⟨470, 66, 8, 6, 84⟩,
  ⟨470, 68, 8, 6, 82⟩,
  ⟨470, 80, 8, 6, 80⟩,
  ⟨470, 82, 8, 6, 100⟩,
  ⟨470, 84, 8, 6, 100⟩,
  ⟨470, 128, 8, 8, 52⟩,
  ⟨470, 130, 6, 8, 82⟩,
  ⟨470, 132, 6, 8, 82⟩,
  ⟨470, 144, 6, 8, 82⟩,
  ⟨470, 146, 6, 8, 96⟩,
  ⟨470, 148, 6, 8, 98⟩,
  ⟨470, 192, 6, 8, 82⟩,
  ⟨470, 194, 6, 8, 98⟩,
  ⟨470, 196, 6, 8, 96⟩,
  ⟨470, 208, 6, 8, 96⟩,
  ⟨470, 210, 6, 8, 102⟩,
  ⟨470, 212, 6, 8, 102⟩,
  ⟨470, 256, 8, 8, 52⟩,
  ⟨470, 258, 6, 8, 82⟩,
  ⟨470, 260, 6, 8, 82⟩,
  ⟨470, 272, 6, 8, 82⟩,
  ⟨470, 274, 6, 8, 96⟩,
  ⟨470, 276, 6, 8, 98⟩,
  ⟨470, 320, 6, 8, 82⟩,
  ⟨470, 322, 6, 8, 98⟩,
  ⟨470, 324, 6, 8, 96⟩,
  ⟨470, 336, 6, 8, 96⟩,
  ⟨470, 338, 6, 8, 102⟩,
  ⟨470, 340, 6, 8, 102⟩,
  ⟨470, 384, 6, 10, 74⟩,
  ⟨470, 386, 4, 10, 84⟩,
  ⟨470, 388, 4, 10, 84⟩,
  ⟨470, 400, 4, 10, 90⟩,
  ⟨470, 402, 4, 10, 88⟩,
  ⟨470, 404, 4, 10, 90⟩,
  ⟨470, 448, 4, 10, 90⟩,
  ⟨470, 450, 4, 10, 90⟩,
  ⟨470, 452, 4, 10, 88⟩,
  ⟨470, 464, 4, 10, 94⟩,
  ⟨470, 466, 4, 10, 88⟩,
  ⟨470, 468, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange470Keys : erdos1011PriceS10A6L7EdgeRange470Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange470Domain 470 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange470Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange470Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange470 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange470Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange470Keys erdos1011PriceS10A6L7EdgeRange470Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange470
