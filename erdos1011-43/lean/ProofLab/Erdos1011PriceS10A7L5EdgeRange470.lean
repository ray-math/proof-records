import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange470Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange470Table : List Erdos1011PriceWitness := [
  ⟨470, 2, 8, 6, 54⟩,
  ⟨470, 4, 8, 6, 54⟩,
  ⟨470, 16, 8, 4, 52⟩,
  ⟨470, 18, 8, 6, 86⟩,
  ⟨470, 20, 8, 6, 86⟩,
  ⟨470, 64, 8, 8, 54⟩,
  ⟨470, 66, 8, 8, 88⟩,
  ⟨470, 68, 8, 8, 88⟩,
  ⟨470, 80, 8, 8, 86⟩,
  ⟨470, 82, 8, 8, 106⟩,
  ⟨470, 84, 8, 8, 106⟩,
  ⟨470, 128, 8, 8, 54⟩,
  ⟨470, 130, 8, 8, 88⟩,
  ⟨470, 132, 8, 8, 88⟩,
  ⟨470, 144, 8, 8, 86⟩,
  ⟨470, 146, 8, 8, 106⟩,
  ⟨470, 148, 8, 8, 106⟩,
  ⟨470, 192, 6, 10, 86⟩,
  ⟨470, 194, 6, 10, 102⟩,
  ⟨470, 196, 6, 10, 102⟩,
  ⟨470, 208, 6, 10, 102⟩,
  ⟨470, 210, 6, 10, 108⟩,
  ⟨470, 212, 6, 10, 108⟩,
  ⟨470, 256, 8, 8, 54⟩,
  ⟨470, 258, 8, 8, 88⟩,
  ⟨470, 260, 8, 8, 88⟩,
  ⟨470, 272, 8, 8, 86⟩,
  ⟨470, 274, 8, 8, 106⟩,
  ⟨470, 276, 8, 8, 106⟩,
  ⟨470, 320, 6, 10, 86⟩,
  ⟨470, 322, 6, 10, 102⟩,
  ⟨470, 324, 6, 10, 102⟩,
  ⟨470, 336, 6, 10, 102⟩,
  ⟨470, 338, 6, 10, 108⟩,
  ⟨470, 340, 6, 10, 108⟩,
  ⟨470, 384, 6, 10, 86⟩,
  ⟨470, 386, 6, 10, 102⟩,
  ⟨470, 388, 6, 10, 102⟩,
  ⟨470, 400, 6, 10, 102⟩,
  ⟨470, 402, 6, 10, 108⟩,
  ⟨470, 404, 6, 10, 108⟩,
  ⟨470, 448, 4, 12, 96⟩,
  ⟨470, 450, 4, 12, 96⟩,
  ⟨470, 452, 4, 12, 96⟩,
  ⟨470, 464, 4, 12, 102⟩,
  ⟨470, 466, 4, 12, 96⟩,
  ⟨470, 468, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange470Keys : erdos1011PriceS10A7L5EdgeRange470Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange470Domain 470 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange470Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange470Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange470 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange470Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange470Keys erdos1011PriceS10A7L5EdgeRange470Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange470
