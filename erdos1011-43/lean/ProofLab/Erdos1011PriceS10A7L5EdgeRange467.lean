import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange467Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange467Table : List Erdos1011PriceWitness := [
  ⟨467, 1, 8, 8, 48⟩,
  ⟨467, 2, 8, 6, 48⟩,
  ⟨467, 16, 8, 6, 48⟩,
  ⟨467, 18, 6, 8, 80⟩,
  ⟨467, 64, 8, 8, 48⟩,
  ⟨467, 65, 6, 8, 80⟩,
  ⟨467, 66, 6, 8, 80⟩,
  ⟨467, 80, 6, 8, 80⟩,
  ⟨467, 82, 6, 8, 96⟩,
  ⟨467, 128, 8, 8, 48⟩,
  ⟨467, 129, 6, 8, 80⟩,
  ⟨467, 130, 6, 8, 80⟩,
  ⟨467, 144, 6, 8, 80⟩,
  ⟨467, 146, 6, 8, 96⟩,
  ⟨467, 192, 6, 8, 80⟩,
  ⟨467, 193, 6, 10, 96⟩,
  ⟨467, 194, 6, 10, 96⟩,
  ⟨467, 208, 6, 10, 96⟩,
  ⟨467, 210, 6, 10, 102⟩,
  ⟨467, 256, 8, 8, 48⟩,
  ⟨467, 257, 6, 8, 80⟩,
  ⟨467, 258, 6, 8, 80⟩,
  ⟨467, 272, 6, 8, 80⟩,
  ⟨467, 274, 6, 8, 96⟩,
  ⟨467, 320, 6, 8, 80⟩,
  ⟨467, 321, 6, 10, 96⟩,
  ⟨467, 322, 6, 10, 96⟩,
  ⟨467, 336, 6, 10, 96⟩,
  ⟨467, 338, 6, 10, 102⟩,
  ⟨467, 384, 6, 8, 80⟩,
  ⟨467, 385, 6, 10, 96⟩,
  ⟨467, 386, 6, 10, 96⟩,
  ⟨467, 400, 6, 10, 96⟩,
  ⟨467, 402, 6, 10, 102⟩,
  ⟨467, 448, 6, 10, 96⟩,
  ⟨467, 449, 4, 12, 104⟩,
  ⟨467, 450, 6, 12, 104⟩,
  ⟨467, 464, 6, 12, 104⟩,
  ⟨467, 466, 6, 12, 100⟩,
  ⟨468, 4, 10, 6, 48⟩,
  ⟨468, 16, 10, 6, 48⟩,
  ⟨468, 20, 8, 8, 76⟩,
  ⟨468, 64, 8, 10, 50⟩,
  ⟨468, 68, 8, 10, 76⟩,
  ⟨468, 80, 8, 10, 76⟩,
  ⟨468, 84, 8, 10, 86⟩,
  ⟨468, 128, 8, 10, 50⟩,
  ⟨468, 132, 8, 10, 76⟩,
  ⟨468, 144, 8, 10, 76⟩,
  ⟨468, 148, 8, 10, 86⟩,
  ⟨468, 192, 8, 10, 76⟩,
  ⟨468, 196, 8, 10, 88⟩,
  ⟨468, 208, 8, 10, 88⟩,
  ⟨468, 212, 8, 12, 84⟩,
  ⟨468, 256, 8, 10, 50⟩,
  ⟨468, 260, 8, 10, 76⟩,
  ⟨468, 272, 8, 10, 76⟩,
  ⟨468, 276, 8, 10, 86⟩,
  ⟨468, 320, 8, 10, 76⟩,
  ⟨468, 324, 8, 10, 88⟩,
  ⟨468, 336, 8, 10, 88⟩,
  ⟨468, 340, 8, 12, 84⟩,
  ⟨468, 384, 8, 10, 76⟩,
  ⟨468, 388, 8, 10, 88⟩,
  ⟨468, 400, 8, 10, 88⟩,
  ⟨468, 404, 8, 12, 84⟩,
  ⟨468, 448, 6, 12, 80⟩,
  ⟨468, 452, 4, 12, 80⟩,
  ⟨468, 464, 4, 12, 80⟩,
  ⟨468, 468, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange467Keys : erdos1011PriceS10A7L5EdgeRange467Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange467Domain 467 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange467Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange467Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange467 {R J : Nat}
    (hR : 467 ≤ R ∧ R < 469) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange467Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange467Keys erdos1011PriceS10A7L5EdgeRange467Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange467
