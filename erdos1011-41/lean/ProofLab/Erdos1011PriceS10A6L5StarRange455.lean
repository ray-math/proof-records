import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange455Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange455Table : List Erdos1011PriceWitness := [
  ⟨455, 1, 8, 6, 48⟩,
  ⟨455, 2, 8, 8, 48⟩,
  ⟨455, 4, 8, 6, 48⟩,
  ⟨455, 5, 6, 8, 80⟩,
  ⟨455, 64, 8, 8, 48⟩,
  ⟨455, 65, 6, 8, 80⟩,
  ⟨455, 66, 6, 8, 80⟩,
  ⟨455, 68, 6, 8, 80⟩,
  ⟨455, 69, 6, 8, 96⟩,
  ⟨455, 128, 8, 8, 48⟩,
  ⟨455, 129, 6, 8, 80⟩,
  ⟨455, 130, 6, 8, 80⟩,
  ⟨455, 132, 6, 8, 80⟩,
  ⟨455, 133, 6, 8, 96⟩,
  ⟨455, 192, 6, 8, 80⟩,
  ⟨455, 193, 6, 10, 96⟩,
  ⟨455, 194, 6, 10, 96⟩,
  ⟨455, 196, 6, 10, 96⟩,
  ⟨455, 197, 6, 10, 102⟩,
  ⟨455, 256, 8, 8, 48⟩,
  ⟨455, 257, 6, 8, 80⟩,
  ⟨455, 258, 6, 8, 80⟩,
  ⟨455, 260, 6, 8, 80⟩,
  ⟨455, 261, 6, 8, 96⟩,
  ⟨455, 320, 6, 8, 80⟩,
  ⟨455, 321, 6, 10, 96⟩,
  ⟨455, 322, 6, 10, 96⟩,
  ⟨455, 324, 6, 10, 96⟩,
  ⟨455, 325, 6, 10, 102⟩,
  ⟨455, 384, 6, 8, 80⟩,
  ⟨455, 385, 6, 10, 96⟩,
  ⟨455, 386, 6, 10, 96⟩,
  ⟨455, 388, 6, 10, 96⟩,
  ⟨455, 389, 6, 10, 102⟩,
  ⟨455, 448, 6, 10, 96⟩,
  ⟨455, 449, 6, 12, 102⟩,
  ⟨455, 450, 4, 12, 100⟩,
  ⟨455, 452, 6, 12, 102⟩,
  ⟨455, 453, 6, 12, 94⟩,
  ⟨456, 8, 10, 8, 38⟩,
  ⟨456, 64, 10, 10, 40⟩,
  ⟨456, 72, 10, 10, 60⟩,
  ⟨456, 128, 10, 10, 40⟩,
  ⟨456, 136, 10, 10, 60⟩,
  ⟨456, 192, 8, 12, 62⟩,
  ⟨456, 200, 8, 12, 66⟩,
  ⟨456, 256, 10, 10, 40⟩,
  ⟨456, 264, 10, 10, 60⟩,
  ⟨456, 320, 8, 12, 62⟩,
  ⟨456, 328, 8, 12, 66⟩,
  ⟨456, 384, 8, 12, 62⟩,
  ⟨456, 392, 8, 12, 66⟩,
  ⟨456, 448, 6, 12, 58⟩,
  ⟨456, 456, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange455Keys : erdos1011PriceS10A6L5StarRange455Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange455Domain 455 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange455Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange455Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange455 {R J : Nat}
    (hR : 455 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange455Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange455Keys erdos1011PriceS10A6L5StarRange455Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange455
