import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange491J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS10A7L5EdgeRange491J0Table : List Erdos1011PriceWitness := [
  ⟨491, 1, 6, 4, 50⟩,
  ⟨491, 2, 6, 4, 50⟩,
  ⟨491, 8, 6, 2, 48⟩,
  ⟨491, 9, 6, 4, 80⟩,
  ⟨491, 10, 6, 4, 80⟩,
  ⟨491, 32, 6, 6, 50⟩,
  ⟨491, 33, 6, 6, 82⟩,
  ⟨491, 34, 6, 6, 82⟩,
  ⟨491, 40, 6, 6, 80⟩,
  ⟨491, 41, 6, 6, 102⟩,
  ⟨491, 42, 6, 6, 102⟩,
  ⟨491, 64, 6, 6, 50⟩,
  ⟨491, 65, 6, 6, 82⟩,
  ⟨491, 66, 6, 6, 82⟩,
  ⟨491, 72, 6, 6, 80⟩,
  ⟨491, 73, 6, 6, 102⟩,
  ⟨491, 74, 6, 6, 102⟩,
  ⟨491, 96, 5, 8, 82⟩,
  ⟨491, 97, 4, 8, 100⟩,
  ⟨491, 98, 4, 8, 100⟩,
  ⟨491, 104, 4, 8, 100⟩,
  ⟨491, 105, 4, 8, 110⟩,
  ⟨491, 106, 4, 8, 110⟩,
  ⟨491, 128, 6, 6, 50⟩,
  ⟨491, 129, 6, 6, 82⟩,
  ⟨491, 130, 6, 6, 82⟩,
  ⟨491, 136, 6, 6, 80⟩,
  ⟨491, 137, 6, 6, 102⟩,
  ⟨491, 138, 6, 6, 102⟩,
  ⟨491, 160, 5, 8, 82⟩,
  ⟨491, 161, 4, 8, 100⟩,
  ⟨491, 162, 4, 8, 100⟩,
  ⟨491, 168, 4, 8, 100⟩,
  ⟨491, 169, 4, 8, 110⟩,
  ⟨491, 170, 4, 8, 110⟩,
  ⟨491, 192, 5, 8, 82⟩,
  ⟨491, 193, 4, 8, 100⟩,
  ⟨491, 194, 4, 8, 100⟩,
  ⟨491, 200, 4, 8, 100⟩,
  ⟨491, 201, 4, 8, 110⟩,
  ⟨491, 202, 4, 8, 110⟩,
  ⟨491, 224, 4, 10, 94⟩,
  ⟨491, 225, 4, 10, 104⟩,
  ⟨491, 226, 4, 10, 104⟩,
  ⟨491, 232, 4, 10, 104⟩,
  ⟨491, 233, 4, 10, 108⟩,
  ⟨491, 234, 4, 10, 108⟩,
  ⟨491, 256, 6, 6, 50⟩,
  ⟨491, 257, 6, 6, 82⟩,
  ⟨491, 258, 6, 6, 82⟩,
  ⟨491, 264, 6, 6, 80⟩,
  ⟨491, 265, 6, 6, 102⟩,
  ⟨491, 266, 6, 6, 102⟩,
  ⟨491, 288, 5, 8, 82⟩,
  ⟨491, 289, 4, 8, 100⟩,
  ⟨491, 290, 4, 8, 100⟩,
  ⟨491, 296, 4, 8, 100⟩,
  ⟨491, 297, 4, 8, 110⟩,
  ⟨491, 298, 4, 8, 110⟩,
  ⟨491, 320, 5, 8, 82⟩,
  ⟨491, 321, 4, 8, 100⟩,
  ⟨491, 322, 4, 8, 100⟩,
  ⟨491, 328, 4, 8, 100⟩,
  ⟨491, 329, 4, 8, 110⟩,
  ⟨491, 330, 4, 8, 110⟩,
  ⟨491, 352, 4, 10, 94⟩,
  ⟨491, 353, 4, 10, 104⟩,
  ⟨491, 354, 4, 10, 104⟩,
  ⟨491, 360, 4, 10, 104⟩,
  ⟨491, 361, 4, 10, 108⟩,
  ⟨491, 362, 4, 10, 108⟩,
  ⟨491, 384, 5, 8, 82⟩,
  ⟨491, 385, 4, 8, 100⟩,
  ⟨491, 386, 4, 8, 100⟩,
  ⟨491, 392, 4, 8, 100⟩,
  ⟨491, 393, 4, 8, 110⟩,
  ⟨491, 394, 4, 8, 110⟩,
  ⟨491, 416, 4, 10, 94⟩,
  ⟨491, 417, 4, 10, 104⟩,
  ⟨491, 418, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange491J0Keys : erdos1011PriceS10A7L5EdgeRange491J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange491J0Domain 491 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange491J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange491J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange491J0 {R J : Nat}
    (hR : 491 ≤ R ∧ R < 492) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange491J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange491J0Keys erdos1011PriceS10A7L5EdgeRange491J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange491J0
