import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange467Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange467Table : List Erdos1011PriceWitness := [
  ⟨467, 1, 6, 8, 48⟩,
  ⟨467, 2, 8, 6, 48⟩,
  ⟨467, 16, 8, 4, 46⟩,
  ⟨467, 17, 6, 8, 74⟩,
  ⟨467, 18, 6, 6, 74⟩,
  ⟨467, 64, 8, 6, 46⟩,
  ⟨467, 66, 6, 6, 76⟩,
  ⟨467, 80, 6, 6, 76⟩,
  ⟨467, 82, 6, 8, 90⟩,
  ⟨467, 128, 6, 8, 48⟩,
  ⟨467, 129, 6, 8, 74⟩,
  ⟨467, 130, 6, 8, 74⟩,
  ⟨467, 144, 6, 8, 74⟩,
  ⟨467, 145, 6, 8, 90⟩,
  ⟨467, 146, 6, 8, 88⟩,
  ⟨467, 192, 6, 8, 74⟩,
  ⟨467, 194, 6, 8, 90⟩,
  ⟨467, 208, 6, 8, 90⟩,
  ⟨467, 210, 6, 8, 96⟩,
  ⟨467, 256, 6, 8, 48⟩,
  ⟨467, 257, 6, 8, 74⟩,
  ⟨467, 258, 6, 8, 74⟩,
  ⟨467, 272, 6, 8, 74⟩,
  ⟨467, 273, 6, 8, 90⟩,
  ⟨467, 274, 6, 8, 88⟩,
  ⟨467, 320, 6, 8, 74⟩,
  ⟨467, 322, 6, 8, 90⟩,
  ⟨467, 336, 6, 8, 90⟩,
  ⟨467, 338, 6, 8, 96⟩,
  ⟨467, 384, 6, 8, 74⟩,
  ⟨467, 385, 4, 10, 86⟩,
  ⟨467, 386, 6, 10, 90⟩,
  ⟨467, 400, 6, 8, 90⟩,
  ⟨467, 401, 4, 10, 92⟩,
  ⟨467, 402, 6, 10, 94⟩,
  ⟨467, 448, 6, 10, 90⟩,
  ⟨467, 450, 4, 10, 96⟩,
  ⟨467, 464, 6, 10, 96⟩,
  ⟨467, 466, 6, 10, 92⟩,
  ⟨468, 4, 8, 6, 48⟩,
  ⟨468, 16, 8, 6, 46⟩,
  ⟨468, 20, 8, 6, 72⟩,
  ⟨468, 64, 8, 6, 48⟩,
  ⟨468, 68, 8, 6, 72⟩,
  ⟨468, 80, 8, 6, 72⟩,
  ⟨468, 84, 8, 8, 80⟩,
  ⟨468, 128, 8, 10, 46⟩,
  ⟨468, 132, 8, 10, 72⟩,
  ⟨468, 144, 8, 8, 72⟩,
  ⟨468, 148, 8, 10, 82⟩,
  ⟨468, 192, 8, 10, 72⟩,
  ⟨468, 196, 8, 10, 82⟩,
  ⟨468, 208, 8, 10, 82⟩,
  ⟨468, 212, 8, 10, 76⟩,
  ⟨468, 256, 8, 10, 46⟩,
  ⟨468, 260, 8, 10, 72⟩,
  ⟨468, 272, 8, 8, 72⟩,
  ⟨468, 276, 8, 10, 82⟩,
  ⟨468, 320, 8, 10, 72⟩,
  ⟨468, 324, 8, 10, 82⟩,
  ⟨468, 336, 8, 10, 82⟩,
  ⟨468, 340, 8, 10, 76⟩,
  ⟨468, 384, 6, 10, 64⟩,
  ⟨468, 388, 4, 10, 74⟩,
  ⟨468, 400, 6, 10, 74⟩,
  ⟨468, 404, 4, 10, 74⟩,
  ⟨468, 448, 4, 10, 74⟩,
  ⟨468, 452, 4, 10, 68⟩,
  ⟨468, 464, 4, 10, 74⟩,
  ⟨468, 468, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange467Keys : erdos1011PriceS10A6L7EdgeRange467Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange467Domain 467 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange467Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange467Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange467 {R J : Nat}
    (hR : 467 ≤ R ∧ R < 469) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange467Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange467Keys erdos1011PriceS10A6L7EdgeRange467Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange467
