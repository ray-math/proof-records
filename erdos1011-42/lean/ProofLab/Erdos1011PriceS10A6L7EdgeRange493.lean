import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange493Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange493Table : List Erdos1011PriceWitness := [
  ⟨493, 1, 6, 4, 48⟩,
  ⟨493, 4, 6, 4, 48⟩,
  ⟨493, 5, 6, 6, 80⟩,
  ⟨493, 8, 6, 4, 48⟩,
  ⟨493, 9, 6, 6, 78⟩,
  ⟨493, 32, 6, 4, 48⟩,
  ⟨493, 33, 6, 6, 78⟩,
  ⟨493, 36, 6, 6, 78⟩,
  ⟨493, 37, 6, 6, 100⟩,
  ⟨493, 40, 6, 6, 80⟩,
  ⟨493, 41, 6, 6, 100⟩,
  ⟨493, 64, 6, 6, 48⟩,
  ⟨493, 68, 6, 6, 80⟩,
  ⟨493, 72, 6, 6, 80⟩,
  ⟨493, 128, 6, 6, 48⟩,
  ⟨493, 129, 6, 6, 80⟩,
  ⟨493, 132, 6, 6, 80⟩,
  ⟨493, 133, 4, 8, 100⟩,
  ⟨493, 136, 6, 6, 80⟩,
  ⟨493, 137, 4, 8, 98⟩,
  ⟨493, 160, 6, 6, 80⟩,
  ⟨493, 161, 4, 8, 98⟩,
  ⟨493, 164, 4, 8, 98⟩,
  ⟨493, 165, 4, 8, 108⟩,
  ⟨493, 168, 4, 8, 100⟩,
  ⟨493, 169, 4, 8, 108⟩,
  ⟨493, 192, 4, 8, 76⟩,
  ⟨493, 196, 4, 8, 92⟩,
  ⟨493, 200, 4, 8, 92⟩,
  ⟨493, 256, 6, 6, 48⟩,
  ⟨493, 257, 6, 6, 80⟩,
  ⟨493, 260, 6, 6, 80⟩,
  ⟨493, 261, 4, 8, 100⟩,
  ⟨493, 264, 6, 6, 80⟩,
  ⟨493, 265, 4, 8, 98⟩,
  ⟨493, 288, 6, 6, 80⟩,
  ⟨493, 289, 4, 8, 98⟩,
  ⟨493, 292, 4, 8, 98⟩,
  ⟨493, 293, 4, 8, 108⟩,
  ⟨493, 296, 4, 8, 100⟩,
  ⟨493, 297, 4, 8, 108⟩,
  ⟨493, 320, 4, 8, 76⟩,
  ⟨493, 324, 4, 8, 92⟩,
  ⟨493, 328, 4, 8, 92⟩,
  ⟨493, 384, 4, 8, 76⟩,
  ⟨493, 385, 4, 8, 92⟩,
  ⟨493, 388, 4, 8, 92⟩,
  ⟨493, 389, 4, 10, 104⟩,
  ⟨493, 392, 4, 8, 92⟩,
  ⟨493, 393, 4, 8, 102⟩,
  ⟨493, 416, 4, 8, 92⟩,
  ⟨493, 417, 4, 8, 102⟩,
  ⟨493, 420, 4, 8, 102⟩,
  ⟨493, 421, 4, 10, 106⟩,
  ⟨493, 424, 4, 10, 104⟩,
  ⟨493, 425, 4, 10, 106⟩,
  ⟨493, 448, 4, 10, 88⟩,
  ⟨493, 452, 3, 10, 97⟩,
  ⟨493, 456, 3, 10, 97⟩]

theorem erdos1011PriceS10A6L7EdgeRange493Keys : erdos1011PriceS10A6L7EdgeRange493Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange493Domain 493 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange493Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange493Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange493 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange493Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange493Keys erdos1011PriceS10A6L7EdgeRange493Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange493
