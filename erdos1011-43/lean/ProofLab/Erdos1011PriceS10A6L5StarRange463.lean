import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange463Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange463Table : List Erdos1011PriceWitness := [
  ⟨463, 1, 6, 4, 52⟩,
  ⟨463, 2, 6, 6, 52⟩,
  ⟨463, 4, 6, 6, 52⟩,
  ⟨463, 5, 6, 6, 84⟩,
  ⟨463, 8, 6, 4, 52⟩,
  ⟨463, 9, 6, 6, 84⟩,
  ⟨463, 10, 6, 6, 84⟩,
  ⟨463, 64, 6, 6, 52⟩,
  ⟨463, 65, 6, 6, 84⟩,
  ⟨463, 66, 6, 8, 84⟩,
  ⟨463, 68, 6, 8, 84⟩,
  ⟨463, 69, 6, 8, 106⟩,
  ⟨463, 72, 6, 6, 84⟩,
  ⟨463, 73, 6, 8, 106⟩,
  ⟨463, 74, 6, 8, 106⟩,
  ⟨463, 128, 6, 6, 52⟩,
  ⟨463, 129, 6, 6, 84⟩,
  ⟨463, 130, 6, 8, 84⟩,
  ⟨463, 132, 6, 8, 84⟩,
  ⟨463, 133, 6, 8, 106⟩,
  ⟨463, 136, 6, 6, 84⟩,
  ⟨463, 137, 6, 8, 106⟩,
  ⟨463, 138, 6, 8, 106⟩,
  ⟨463, 192, 6, 8, 84⟩,
  ⟨463, 193, 6, 8, 106⟩,
  ⟨463, 194, 4, 10, 106⟩,
  ⟨463, 196, 4, 10, 106⟩,
  ⟨463, 197, 4, 10, 116⟩,
  ⟨463, 200, 6, 8, 106⟩,
  ⟨463, 201, 5, 10, 120⟩,
  ⟨463, 202, 4, 10, 116⟩,
  ⟨463, 256, 6, 6, 52⟩,
  ⟨463, 257, 6, 6, 84⟩,
  ⟨463, 258, 6, 8, 84⟩,
  ⟨463, 260, 6, 8, 84⟩,
  ⟨463, 261, 6, 8, 106⟩,
  ⟨463, 264, 6, 6, 84⟩,
  ⟨463, 265, 6, 8, 106⟩,
  ⟨463, 266, 6, 8, 106⟩,
  ⟨463, 320, 6, 8, 84⟩,
  ⟨463, 321, 6, 8, 106⟩,
  ⟨463, 322, 4, 10, 106⟩,
  ⟨463, 324, 4, 10, 106⟩,
  ⟨463, 325, 4, 10, 116⟩,
  ⟨463, 328, 6, 8, 106⟩,
  ⟨463, 329, 5, 10, 120⟩,
  ⟨463, 330, 4, 10, 116⟩,
  ⟨463, 384, 6, 8, 84⟩,
  ⟨463, 385, 6, 8, 106⟩,
  ⟨463, 386, 4, 10, 106⟩,
  ⟨463, 388, 4, 10, 106⟩,
  ⟨463, 389, 4, 10, 116⟩,
  ⟨463, 392, 6, 8, 106⟩,
  ⟨463, 393, 5, 10, 120⟩,
  ⟨463, 394, 4, 10, 116⟩,
  ⟨463, 448, 4, 10, 104⟩,
  ⟨463, 449, 4, 10, 114⟩,
  ⟨463, 450, 4, 12, 110⟩,
  ⟨463, 452, 4, 12, 110⟩,
  ⟨463, 453, 4, 12, 112⟩,
  ⟨463, 456, 4, 10, 114⟩,
  ⟨463, 457, 4, 12, 120⟩,
  ⟨463, 458, 4, 12, 112⟩,
  ⟨464, 16, 10, 8, 38⟩,
  ⟨464, 64, 10, 10, 40⟩,
  ⟨464, 80, 10, 10, 60⟩,
  ⟨464, 128, 10, 10, 40⟩,
  ⟨464, 144, 10, 10, 60⟩,
  ⟨464, 192, 8, 12, 62⟩,
  ⟨464, 208, 8, 12, 66⟩,
  ⟨464, 256, 10, 10, 40⟩,
  ⟨464, 272, 10, 10, 60⟩,
  ⟨464, 320, 8, 12, 62⟩,
  ⟨464, 336, 8, 12, 66⟩,
  ⟨464, 384, 8, 12, 62⟩,
  ⟨464, 400, 8, 12, 66⟩,
  ⟨464, 448, 6, 12, 58⟩,
  ⟨464, 464, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange463Keys : erdos1011PriceS10A6L5StarRange463Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange463Domain 463 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange463Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange463Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange463 {R J : Nat}
    (hR : 463 ≤ R ∧ R < 465) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange463Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange463Keys erdos1011PriceS10A6L5StarRange463Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange463
