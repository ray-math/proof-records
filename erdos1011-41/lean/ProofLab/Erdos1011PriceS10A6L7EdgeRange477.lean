import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange477Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange477Table : List Erdos1011PriceWitness := [
  ⟨477, 1, 6, 4, 48⟩,
  ⟨477, 4, 6, 4, 48⟩,
  ⟨477, 5, 6, 6, 80⟩,
  ⟨477, 8, 6, 6, 48⟩,
  ⟨477, 9, 6, 6, 80⟩,
  ⟨477, 16, 6, 4, 48⟩,
  ⟨477, 17, 6, 6, 78⟩,
  ⟨477, 20, 6, 6, 78⟩,
  ⟨477, 21, 6, 6, 100⟩,
  ⟨477, 64, 6, 4, 48⟩,
  ⟨477, 68, 6, 6, 78⟩,
  ⟨477, 72, 6, 6, 80⟩,
  ⟨477, 80, 6, 6, 80⟩,
  ⟨477, 84, 6, 6, 100⟩,
  ⟨477, 128, 6, 6, 48⟩,
  ⟨477, 129, 6, 6, 80⟩,
  ⟨477, 132, 6, 6, 80⟩,
  ⟨477, 133, 4, 8, 100⟩,
  ⟨477, 136, 4, 8, 76⟩,
  ⟨477, 137, 4, 8, 92⟩,
  ⟨477, 144, 6, 6, 80⟩,
  ⟨477, 145, 4, 8, 98⟩,
  ⟨477, 148, 4, 8, 98⟩,
  ⟨477, 149, 4, 8, 108⟩,
  ⟨477, 192, 6, 6, 80⟩,
  ⟨477, 196, 4, 8, 98⟩,
  ⟨477, 200, 4, 8, 92⟩,
  ⟨477, 208, 4, 8, 100⟩,
  ⟨477, 212, 4, 8, 108⟩,
  ⟨477, 256, 6, 6, 48⟩,
  ⟨477, 257, 6, 6, 80⟩,
  ⟨477, 260, 6, 6, 80⟩,
  ⟨477, 261, 4, 8, 100⟩,
  ⟨477, 264, 4, 8, 76⟩,
  ⟨477, 265, 4, 8, 92⟩,
  ⟨477, 272, 6, 6, 80⟩,
  ⟨477, 273, 4, 8, 98⟩,
  ⟨477, 276, 4, 8, 98⟩,
  ⟨477, 277, 4, 8, 108⟩,
  ⟨477, 320, 6, 6, 80⟩,
  ⟨477, 324, 4, 8, 98⟩,
  ⟨477, 328, 4, 8, 92⟩,
  ⟨477, 336, 4, 8, 100⟩,
  ⟨477, 340, 4, 8, 108⟩,
  ⟨477, 384, 4, 8, 76⟩,
  ⟨477, 385, 4, 8, 92⟩,
  ⟨477, 388, 4, 8, 92⟩,
  ⟨477, 389, 4, 10, 104⟩,
  ⟨477, 392, 4, 10, 88⟩,
  ⟨477, 393, 3, 10, 97⟩,
  ⟨477, 400, 4, 8, 92⟩,
  ⟨477, 401, 4, 8, 102⟩,
  ⟨477, 404, 4, 8, 102⟩,
  ⟨477, 405, 4, 10, 106⟩,
  ⟨477, 448, 4, 8, 92⟩,
  ⟨477, 452, 4, 8, 102⟩,
  ⟨477, 456, 3, 10, 97⟩,
  ⟨477, 464, 4, 10, 104⟩,
  ⟨477, 468, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange477Keys : erdos1011PriceS10A6L7EdgeRange477Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange477Domain 477 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange477Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange477Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange477 {R J : Nat}
    (hR : 477 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange477Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange477Keys erdos1011PriceS10A6L7EdgeRange477Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange477
