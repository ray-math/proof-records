import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange489Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 8, 4, 46⟩,
  ⟨489, 8, 8, 4, 46⟩,
  ⟨489, 9, 6, 6, 76⟩,
  ⟨489, 32, 8, 8, 48⟩,
  ⟨489, 33, 6, 8, 76⟩,
  ⟨489, 40, 6, 8, 76⟩,
  ⟨489, 41, 6, 8, 90⟩,
  ⟨489, 64, 8, 8, 48⟩,
  ⟨489, 65, 6, 8, 76⟩,
  ⟨489, 72, 6, 8, 76⟩,
  ⟨489, 73, 6, 8, 90⟩,
  ⟨489, 96, 6, 8, 76⟩,
  ⟨489, 97, 6, 8, 92⟩,
  ⟨489, 104, 6, 8, 92⟩,
  ⟨489, 105, 6, 10, 96⟩,
  ⟨489, 128, 8, 8, 48⟩,
  ⟨489, 129, 6, 8, 76⟩,
  ⟨489, 136, 6, 8, 76⟩,
  ⟨489, 137, 6, 8, 90⟩,
  ⟨489, 160, 6, 8, 76⟩,
  ⟨489, 161, 6, 8, 92⟩,
  ⟨489, 168, 6, 8, 92⟩,
  ⟨489, 169, 6, 10, 96⟩,
  ⟨489, 192, 6, 8, 76⟩,
  ⟨489, 193, 6, 8, 92⟩,
  ⟨489, 200, 6, 8, 92⟩,
  ⟨489, 201, 6, 10, 96⟩,
  ⟨489, 224, 4, 10, 92⟩,
  ⟨489, 225, 4, 10, 98⟩,
  ⟨489, 232, 4, 10, 98⟩,
  ⟨489, 233, 6, 10, 94⟩,
  ⟨489, 256, 8, 8, 48⟩,
  ⟨489, 257, 6, 8, 76⟩,
  ⟨489, 264, 6, 8, 76⟩,
  ⟨489, 265, 6, 8, 90⟩,
  ⟨489, 288, 6, 8, 76⟩,
  ⟨489, 289, 6, 8, 92⟩,
  ⟨489, 296, 6, 8, 92⟩,
  ⟨489, 297, 6, 10, 96⟩,
  ⟨489, 320, 6, 8, 76⟩,
  ⟨489, 321, 6, 8, 92⟩,
  ⟨489, 328, 6, 8, 92⟩,
  ⟨489, 329, 6, 10, 96⟩,
  ⟨489, 352, 4, 10, 92⟩,
  ⟨489, 353, 4, 10, 98⟩,
  ⟨489, 360, 4, 10, 98⟩,
  ⟨489, 361, 6, 10, 94⟩,
  ⟨489, 384, 6, 8, 76⟩,
  ⟨489, 385, 6, 8, 92⟩,
  ⟨489, 392, 6, 8, 92⟩,
  ⟨489, 393, 6, 10, 96⟩,
  ⟨489, 416, 4, 10, 92⟩,
  ⟨489, 417, 4, 10, 98⟩,
  ⟨489, 424, 4, 10, 98⟩,
  ⟨489, 425, 6, 10, 94⟩,
  ⟨489, 448, 4, 10, 92⟩,
  ⟨489, 449, 4, 10, 98⟩,
  ⟨489, 456, 4, 10, 98⟩,
  ⟨489, 457, 6, 10, 94⟩,
  ⟨489, 480, 2, 12, 82⟩,
  ⟨489, 481, 0, 12, 76⟩,
  ⟨489, 488, 0, 12, 76⟩,
  ⟨489, 489, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange489Keys : erdos1011PriceS10A6L5StarRange489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange489Domain 489 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange489Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 490) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange489Keys erdos1011PriceS10A6L5StarRange489Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange489
