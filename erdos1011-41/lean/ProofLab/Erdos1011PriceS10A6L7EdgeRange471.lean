import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange471Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange471Table : List Erdos1011PriceWitness := [
  ⟨471, 1, 6, 6, 50⟩,
  ⟨471, 2, 6, 6, 50⟩,
  ⟨471, 4, 6, 4, 50⟩,
  ⟨471, 5, 6, 6, 82⟩,
  ⟨471, 16, 6, 2, 48⟩,
  ⟨471, 17, 6, 6, 80⟩,
  ⟨471, 18, 6, 6, 80⟩,
  ⟨471, 20, 6, 4, 80⟩,
  ⟨471, 21, 6, 6, 102⟩,
  ⟨471, 64, 6, 4, 50⟩,
  ⟨471, 66, 6, 6, 82⟩,
  ⟨471, 68, 6, 6, 80⟩,
  ⟨471, 80, 6, 4, 80⟩,
  ⟨471, 82, 6, 6, 102⟩,
  ⟨471, 84, 6, 6, 100⟩,
  ⟨471, 128, 6, 6, 50⟩,
  ⟨471, 129, 5, 8, 82⟩,
  ⟨471, 130, 5, 8, 82⟩,
  ⟨471, 132, 6, 6, 82⟩,
  ⟨471, 133, 4, 8, 100⟩,
  ⟨471, 144, 6, 6, 80⟩,
  ⟨471, 145, 4, 8, 100⟩,
  ⟨471, 146, 4, 8, 100⟩,
  ⟨471, 148, 6, 6, 102⟩,
  ⟨471, 149, 4, 8, 110⟩,
  ⟨471, 192, 6, 6, 82⟩,
  ⟨471, 194, 4, 8, 100⟩,
  ⟨471, 196, 5, 8, 102⟩,
  ⟨471, 208, 6, 6, 102⟩,
  ⟨471, 210, 4, 8, 110⟩,
  ⟨471, 212, 5, 8, 112⟩,
  ⟨471, 256, 6, 6, 50⟩,
  ⟨471, 257, 5, 8, 82⟩,
  ⟨471, 258, 5, 8, 82⟩,
  ⟨471, 260, 6, 6, 82⟩,
  ⟨471, 261, 4, 8, 100⟩,
  ⟨471, 272, 6, 6, 80⟩,
  ⟨471, 273, 4, 8, 100⟩,
  ⟨471, 274, 4, 8, 100⟩,
  ⟨471, 276, 6, 6, 102⟩,
  ⟨471, 277, 4, 8, 110⟩,
  ⟨471, 320, 6, 6, 82⟩,
  ⟨471, 322, 4, 8, 100⟩,
  ⟨471, 324, 5, 8, 102⟩,
  ⟨471, 336, 6, 6, 102⟩,
  ⟨471, 338, 4, 8, 110⟩,
  ⟨471, 340, 5, 8, 112⟩,
  ⟨471, 384, 4, 8, 82⟩,
  ⟨471, 385, 4, 10, 94⟩,
  ⟨471, 386, 4, 10, 94⟩,
  ⟨471, 388, 4, 8, 98⟩,
  ⟨471, 389, 4, 10, 104⟩,
  ⟨471, 400, 4, 8, 98⟩,
  ⟨471, 401, 4, 10, 104⟩,
  ⟨471, 402, 4, 10, 104⟩,
  ⟨471, 404, 4, 8, 108⟩,
  ⟨471, 405, 4, 10, 108⟩,
  ⟨471, 448, 4, 8, 98⟩,
  ⟨471, 450, 4, 10, 104⟩,
  ⟨471, 452, 4, 8, 108⟩,
  ⟨471, 464, 4, 8, 108⟩,
  ⟨471, 466, 4, 10, 108⟩,
  ⟨471, 468, 4, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange471Keys : erdos1011PriceS10A6L7EdgeRange471Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange471Domain 471 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange471Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange471Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange471 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 472) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange471Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange471Keys erdos1011PriceS10A6L7EdgeRange471Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange471
