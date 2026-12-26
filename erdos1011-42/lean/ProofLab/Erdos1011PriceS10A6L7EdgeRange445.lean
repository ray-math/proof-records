import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange445Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange445Table : List Erdos1011PriceWitness := [
  ⟨445, 1, 6, 2, 48⟩,
  ⟨445, 4, 6, 4, 50⟩,
  ⟨445, 5, 6, 4, 80⟩,
  ⟨445, 8, 6, 6, 50⟩,
  ⟨445, 9, 6, 6, 80⟩,
  ⟨445, 16, 6, 6, 50⟩,
  ⟨445, 17, 6, 6, 80⟩,
  ⟨445, 20, 6, 6, 82⟩,
  ⟨445, 21, 6, 6, 102⟩,
  ⟨445, 32, 6, 4, 50⟩,
  ⟨445, 33, 6, 4, 80⟩,
  ⟨445, 36, 6, 6, 80⟩,
  ⟨445, 37, 6, 6, 100⟩,
  ⟨445, 40, 6, 6, 82⟩,
  ⟨445, 41, 6, 6, 102⟩,
  ⟨445, 128, 6, 6, 50⟩,
  ⟨445, 129, 6, 6, 80⟩,
  ⟨445, 132, 6, 6, 82⟩,
  ⟨445, 133, 6, 6, 102⟩,
  ⟨445, 136, 5, 8, 82⟩,
  ⟨445, 137, 4, 8, 100⟩,
  ⟨445, 144, 5, 8, 82⟩,
  ⟨445, 145, 4, 8, 100⟩,
  ⟨445, 148, 4, 8, 100⟩,
  ⟨445, 149, 4, 8, 110⟩,
  ⟨445, 160, 6, 6, 82⟩,
  ⟨445, 161, 6, 6, 102⟩,
  ⟨445, 164, 5, 8, 102⟩,
  ⟨445, 165, 5, 8, 112⟩,
  ⟨445, 168, 4, 8, 100⟩,
  ⟨445, 169, 4, 8, 110⟩,
  ⟨445, 256, 6, 6, 50⟩,
  ⟨445, 257, 6, 6, 80⟩,
  ⟨445, 260, 6, 6, 82⟩,
  ⟨445, 261, 6, 6, 102⟩,
  ⟨445, 264, 5, 8, 82⟩,
  ⟨445, 265, 4, 8, 100⟩,
  ⟨445, 272, 5, 8, 82⟩,
  ⟨445, 273, 4, 8, 100⟩,
  ⟨445, 276, 4, 8, 100⟩,
  ⟨445, 277, 4, 8, 110⟩,
  ⟨445, 288, 6, 6, 82⟩,
  ⟨445, 289, 6, 6, 102⟩,
  ⟨445, 292, 5, 8, 102⟩,
  ⟨445, 293, 5, 8, 112⟩,
  ⟨445, 296, 4, 8, 100⟩,
  ⟨445, 297, 4, 8, 110⟩,
  ⟨445, 384, 4, 8, 82⟩,
  ⟨445, 385, 4, 8, 98⟩,
  ⟨445, 388, 4, 8, 98⟩,
  ⟨445, 389, 4, 8, 108⟩,
  ⟨445, 392, 4, 10, 94⟩,
  ⟨445, 393, 4, 10, 104⟩,
  ⟨445, 400, 4, 10, 94⟩,
  ⟨445, 401, 4, 10, 104⟩,
  ⟨445, 404, 4, 10, 104⟩,
  ⟨445, 405, 4, 10, 108⟩,
  ⟨445, 416, 4, 8, 98⟩,
  ⟨445, 417, 4, 8, 108⟩,
  ⟨445, 420, 4, 8, 108⟩,
  ⟨445, 421, 4, 10, 112⟩,
  ⟨445, 424, 4, 10, 104⟩,
  ⟨445, 425, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange445Keys : erdos1011PriceS10A6L7EdgeRange445Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange445Domain 445 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange445Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange445Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange445 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange445Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange445Keys erdos1011PriceS10A6L7EdgeRange445Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange445
