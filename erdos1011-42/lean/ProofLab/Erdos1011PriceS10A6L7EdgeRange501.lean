import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange501Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange501Table : List Erdos1011PriceWitness := [
  ⟨501, 1, 6, 4, 50⟩,
  ⟨501, 4, 6, 2, 48⟩,
  ⟨501, 5, 6, 4, 80⟩,
  ⟨501, 16, 6, 4, 50⟩,
  ⟨501, 17, 6, 6, 80⟩,
  ⟨501, 20, 6, 4, 80⟩,
  ⟨501, 21, 6, 6, 100⟩,
  ⟨501, 32, 6, 6, 50⟩,
  ⟨501, 33, 6, 6, 82⟩,
  ⟨501, 36, 6, 6, 80⟩,
  ⟨501, 37, 6, 6, 102⟩,
  ⟨501, 64, 6, 6, 50⟩,
  ⟨501, 68, 6, 6, 80⟩,
  ⟨501, 80, 6, 6, 82⟩,
  ⟨501, 84, 6, 6, 102⟩,
  ⟨501, 128, 6, 6, 50⟩,
  ⟨501, 129, 6, 6, 82⟩,
  ⟨501, 132, 6, 6, 80⟩,
  ⟨501, 133, 6, 6, 102⟩,
  ⟨501, 144, 6, 6, 82⟩,
  ⟨501, 145, 5, 8, 102⟩,
  ⟨501, 148, 6, 6, 102⟩,
  ⟨501, 149, 5, 8, 112⟩,
  ⟨501, 160, 5, 8, 82⟩,
  ⟨501, 161, 4, 8, 100⟩,
  ⟨501, 164, 4, 8, 100⟩,
  ⟨501, 165, 4, 8, 110⟩,
  ⟨501, 192, 5, 8, 82⟩,
  ⟨501, 196, 4, 8, 100⟩,
  ⟨501, 208, 4, 8, 100⟩,
  ⟨501, 212, 4, 8, 110⟩,
  ⟨501, 256, 6, 6, 50⟩,
  ⟨501, 257, 6, 6, 82⟩,
  ⟨501, 260, 6, 6, 80⟩,
  ⟨501, 261, 6, 6, 102⟩,
  ⟨501, 272, 6, 6, 82⟩,
  ⟨501, 273, 5, 8, 102⟩,
  ⟨501, 276, 6, 6, 102⟩,
  ⟨501, 277, 5, 8, 112⟩,
  ⟨501, 288, 5, 8, 82⟩,
  ⟨501, 289, 4, 8, 100⟩,
  ⟨501, 292, 4, 8, 100⟩,
  ⟨501, 293, 4, 8, 110⟩,
  ⟨501, 320, 5, 8, 82⟩,
  ⟨501, 324, 4, 8, 100⟩,
  ⟨501, 336, 4, 8, 100⟩,
  ⟨501, 340, 4, 8, 110⟩,
  ⟨501, 384, 4, 8, 82⟩,
  ⟨501, 385, 4, 8, 98⟩,
  ⟨501, 388, 4, 8, 98⟩,
  ⟨501, 389, 4, 8, 108⟩,
  ⟨501, 400, 4, 8, 98⟩,
  ⟨501, 401, 4, 8, 108⟩,
  ⟨501, 404, 4, 8, 108⟩,
  ⟨501, 405, 4, 10, 112⟩,
  ⟨501, 416, 4, 10, 94⟩,
  ⟨501, 417, 4, 10, 104⟩,
  ⟨501, 420, 4, 10, 104⟩,
  ⟨501, 421, 4, 10, 108⟩,
  ⟨501, 448, 4, 10, 94⟩,
  ⟨501, 452, 4, 10, 104⟩,
  ⟨501, 464, 4, 10, 104⟩,
  ⟨501, 468, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange501Keys : erdos1011PriceS10A6L7EdgeRange501Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange501Domain 501 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange501Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange501Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange501 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange501Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange501Keys erdos1011PriceS10A6L7EdgeRange501Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange501
