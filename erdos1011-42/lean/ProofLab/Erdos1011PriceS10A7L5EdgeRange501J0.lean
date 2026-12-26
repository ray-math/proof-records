import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange501J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS10A7L5EdgeRange501J0Table : List Erdos1011PriceWitness := [
  ⟨501, 1, 6, 4, 50⟩,
  ⟨501, 4, 6, 2, 48⟩,
  ⟨501, 5, 6, 4, 80⟩,
  ⟨501, 16, 6, 4, 50⟩,
  ⟨501, 20, 6, 4, 80⟩,
  ⟨501, 32, 6, 6, 50⟩,
  ⟨501, 33, 6, 6, 82⟩,
  ⟨501, 36, 6, 6, 80⟩,
  ⟨501, 37, 6, 6, 102⟩,
  ⟨501, 48, 6, 6, 82⟩,
  ⟨501, 52, 6, 6, 102⟩,
  ⟨501, 64, 6, 6, 50⟩,
  ⟨501, 65, 6, 6, 82⟩,
  ⟨501, 68, 6, 6, 80⟩,
  ⟨501, 69, 6, 6, 102⟩,
  ⟨501, 80, 6, 6, 82⟩,
  ⟨501, 84, 6, 6, 102⟩,
  ⟨501, 96, 5, 8, 82⟩,
  ⟨501, 97, 4, 8, 100⟩,
  ⟨501, 100, 4, 8, 100⟩,
  ⟨501, 101, 4, 8, 110⟩,
  ⟨501, 112, 4, 8, 100⟩,
  ⟨501, 116, 4, 8, 110⟩,
  ⟨501, 128, 6, 6, 50⟩,
  ⟨501, 129, 6, 6, 82⟩,
  ⟨501, 132, 6, 6, 80⟩,
  ⟨501, 133, 6, 6, 102⟩,
  ⟨501, 144, 6, 6, 82⟩,
  ⟨501, 148, 6, 6, 102⟩,
  ⟨501, 160, 5, 8, 82⟩,
  ⟨501, 161, 4, 8, 100⟩,
  ⟨501, 164, 4, 8, 100⟩,
  ⟨501, 165, 4, 8, 110⟩,
  ⟨501, 176, 4, 8, 100⟩,
  ⟨501, 180, 4, 8, 110⟩,
  ⟨501, 192, 5, 8, 82⟩,
  ⟨501, 193, 4, 8, 100⟩,
  ⟨501, 196, 4, 8, 100⟩,
  ⟨501, 197, 4, 8, 110⟩,
  ⟨501, 208, 4, 8, 100⟩,
  ⟨501, 212, 4, 8, 110⟩,
  ⟨501, 224, 4, 10, 94⟩,
  ⟨501, 225, 4, 10, 104⟩,
  ⟨501, 228, 4, 10, 104⟩,
  ⟨501, 229, 4, 10, 108⟩,
  ⟨501, 240, 4, 10, 104⟩,
  ⟨501, 244, 4, 10, 108⟩,
  ⟨501, 256, 6, 6, 50⟩,
  ⟨501, 257, 6, 6, 82⟩,
  ⟨501, 260, 6, 6, 80⟩,
  ⟨501, 261, 6, 6, 102⟩,
  ⟨501, 272, 6, 6, 82⟩,
  ⟨501, 276, 6, 6, 102⟩,
  ⟨501, 288, 5, 8, 82⟩,
  ⟨501, 289, 4, 8, 100⟩,
  ⟨501, 292, 4, 8, 100⟩,
  ⟨501, 293, 4, 8, 110⟩,
  ⟨501, 304, 4, 8, 100⟩,
  ⟨501, 308, 4, 8, 110⟩,
  ⟨501, 320, 5, 8, 82⟩,
  ⟨501, 321, 4, 8, 100⟩,
  ⟨501, 324, 4, 8, 100⟩,
  ⟨501, 325, 4, 8, 110⟩,
  ⟨501, 336, 4, 8, 100⟩,
  ⟨501, 340, 4, 8, 110⟩,
  ⟨501, 352, 4, 10, 94⟩,
  ⟨501, 353, 4, 10, 104⟩,
  ⟨501, 356, 4, 10, 104⟩,
  ⟨501, 357, 4, 10, 108⟩,
  ⟨501, 368, 4, 10, 104⟩,
  ⟨501, 372, 4, 10, 108⟩,
  ⟨501, 384, 5, 8, 82⟩,
  ⟨501, 385, 4, 8, 100⟩,
  ⟨501, 388, 4, 8, 100⟩,
  ⟨501, 389, 4, 8, 110⟩,
  ⟨501, 400, 4, 8, 100⟩,
  ⟨501, 404, 4, 8, 110⟩,
  ⟨501, 416, 4, 10, 94⟩,
  ⟨501, 417, 4, 10, 104⟩,
  ⟨501, 420, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange501J0Keys : erdos1011PriceS10A7L5EdgeRange501J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange501J0Domain 501 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange501J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange501J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange501J0 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange501J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange501J0Keys erdos1011PriceS10A7L5EdgeRange501J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange501J0
