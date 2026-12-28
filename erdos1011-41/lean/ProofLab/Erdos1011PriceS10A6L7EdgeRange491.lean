import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange491Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange491Table : List Erdos1011PriceWitness := [
  ⟨491, 1, 6, 6, 50⟩,
  ⟨491, 2, 6, 4, 50⟩,
  ⟨491, 8, 6, 2, 48⟩,
  ⟨491, 9, 6, 6, 80⟩,
  ⟨491, 10, 6, 4, 80⟩,
  ⟨491, 32, 6, 4, 50⟩,
  ⟨491, 33, 6, 6, 82⟩,
  ⟨491, 34, 6, 6, 80⟩,
  ⟨491, 40, 6, 4, 80⟩,
  ⟨491, 41, 6, 6, 102⟩,
  ⟨491, 42, 6, 6, 100⟩,
  ⟨491, 64, 6, 6, 50⟩,
  ⟨491, 66, 6, 6, 82⟩,
  ⟨491, 72, 6, 6, 80⟩,
  ⟨491, 74, 6, 6, 102⟩,
  ⟨491, 128, 6, 6, 50⟩,
  ⟨491, 129, 5, 8, 82⟩,
  ⟨491, 130, 6, 6, 82⟩,
  ⟨491, 136, 6, 6, 80⟩,
  ⟨491, 137, 4, 8, 100⟩,
  ⟨491, 138, 6, 6, 102⟩,
  ⟨491, 160, 6, 6, 82⟩,
  ⟨491, 161, 4, 8, 100⟩,
  ⟨491, 162, 5, 8, 102⟩,
  ⟨491, 168, 6, 6, 102⟩,
  ⟨491, 169, 4, 8, 110⟩,
  ⟨491, 170, 5, 8, 112⟩,
  ⟨491, 192, 5, 8, 82⟩,
  ⟨491, 194, 4, 8, 100⟩,
  ⟨491, 200, 4, 8, 100⟩,
  ⟨491, 202, 4, 8, 110⟩,
  ⟨491, 256, 6, 6, 50⟩,
  ⟨491, 257, 5, 8, 82⟩,
  ⟨491, 258, 6, 6, 82⟩,
  ⟨491, 264, 6, 6, 80⟩,
  ⟨491, 265, 4, 8, 100⟩,
  ⟨491, 266, 6, 6, 102⟩,
  ⟨491, 288, 6, 6, 82⟩,
  ⟨491, 289, 4, 8, 100⟩,
  ⟨491, 290, 5, 8, 102⟩,
  ⟨491, 296, 6, 6, 102⟩,
  ⟨491, 297, 4, 8, 110⟩,
  ⟨491, 298, 5, 8, 112⟩,
  ⟨491, 320, 5, 8, 82⟩,
  ⟨491, 322, 4, 8, 100⟩,
  ⟨491, 328, 4, 8, 100⟩,
  ⟨491, 330, 4, 8, 110⟩,
  ⟨491, 384, 4, 8, 82⟩,
  ⟨491, 385, 4, 10, 94⟩,
  ⟨491, 386, 4, 8, 98⟩,
  ⟨491, 392, 4, 8, 98⟩,
  ⟨491, 393, 4, 10, 104⟩,
  ⟨491, 394, 4, 8, 108⟩,
  ⟨491, 416, 4, 8, 98⟩,
  ⟨491, 417, 4, 10, 104⟩,
  ⟨491, 418, 4, 8, 108⟩,
  ⟨491, 424, 4, 8, 108⟩,
  ⟨491, 425, 4, 10, 108⟩,
  ⟨491, 426, 4, 10, 112⟩,
  ⟨491, 448, 4, 10, 94⟩,
  ⟨491, 450, 4, 10, 104⟩,
  ⟨491, 456, 4, 10, 104⟩,
  ⟨491, 458, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange491Keys : erdos1011PriceS10A6L7EdgeRange491Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange491Domain 491 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange491Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange491Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange491 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 492) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange491Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange491Keys erdos1011PriceS10A6L7EdgeRange491Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange491
