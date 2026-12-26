import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange459Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange459Table : List Erdos1011PriceWitness := [
  ⟨459, 1, 6, 8, 48⟩,
  ⟨459, 2, 8, 6, 46⟩,
  ⟨459, 8, 8, 4, 46⟩,
  ⟨459, 9, 6, 8, 74⟩,
  ⟨459, 10, 6, 6, 76⟩,
  ⟨459, 64, 8, 6, 48⟩,
  ⟨459, 66, 6, 6, 76⟩,
  ⟨459, 72, 6, 6, 74⟩,
  ⟨459, 74, 6, 8, 90⟩,
  ⟨459, 128, 6, 8, 48⟩,
  ⟨459, 129, 6, 8, 74⟩,
  ⟨459, 130, 6, 8, 74⟩,
  ⟨459, 136, 6, 8, 74⟩,
  ⟨459, 137, 6, 8, 90⟩,
  ⟨459, 138, 6, 8, 90⟩,
  ⟨459, 192, 6, 8, 74⟩,
  ⟨459, 194, 6, 8, 90⟩,
  ⟨459, 200, 6, 8, 88⟩,
  ⟨459, 202, 6, 8, 96⟩,
  ⟨459, 256, 6, 8, 48⟩,
  ⟨459, 257, 6, 8, 74⟩,
  ⟨459, 258, 6, 8, 74⟩,
  ⟨459, 264, 6, 8, 74⟩,
  ⟨459, 265, 6, 8, 90⟩,
  ⟨459, 266, 6, 8, 90⟩,
  ⟨459, 320, 6, 8, 74⟩,
  ⟨459, 322, 6, 8, 90⟩,
  ⟨459, 328, 6, 8, 88⟩,
  ⟨459, 330, 6, 8, 96⟩,
  ⟨459, 384, 6, 8, 74⟩,
  ⟨459, 385, 4, 10, 86⟩,
  ⟨459, 386, 6, 10, 90⟩,
  ⟨459, 392, 6, 8, 90⟩,
  ⟨459, 393, 4, 10, 92⟩,
  ⟨459, 394, 6, 10, 96⟩,
  ⟨459, 448, 6, 10, 90⟩,
  ⟨459, 450, 4, 10, 96⟩,
  ⟨459, 456, 6, 10, 94⟩,
  ⟨459, 458, 6, 10, 92⟩,
  ⟨460, 4, 8, 8, 40⟩,
  ⟨460, 8, 8, 8, 40⟩,
  ⟨460, 64, 8, 6, 40⟩,
  ⟨460, 68, 8, 8, 64⟩,
  ⟨460, 72, 8, 8, 64⟩,
  ⟨460, 128, 8, 8, 40⟩,
  ⟨460, 132, 8, 8, 68⟩,
  ⟨460, 136, 8, 8, 68⟩,
  ⟨460, 192, 8, 8, 66⟩,
  ⟨460, 196, 6, 10, 78⟩,
  ⟨460, 200, 6, 10, 78⟩,
  ⟨460, 256, 8, 8, 40⟩,
  ⟨460, 260, 8, 8, 68⟩,
  ⟨460, 264, 8, 8, 68⟩,
  ⟨460, 320, 8, 8, 66⟩,
  ⟨460, 324, 6, 10, 78⟩,
  ⟨460, 328, 6, 10, 78⟩,
  ⟨460, 384, 6, 10, 66⟩,
  ⟨460, 388, 6, 10, 76⟩,
  ⟨460, 392, 6, 10, 76⟩,
  ⟨460, 448, 6, 10, 76⟩,
  ⟨460, 452, 6, 10, 76⟩,
  ⟨460, 456, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange459Keys : erdos1011PriceS10A6L7EdgeRange459Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange459Domain 459 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange459Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange459Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange459 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange459Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange459Keys erdos1011PriceS10A6L7EdgeRange459Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange459
