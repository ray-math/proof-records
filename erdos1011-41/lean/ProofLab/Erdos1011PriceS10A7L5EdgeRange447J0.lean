import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange447J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS10A7L5EdgeRange447J0Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 4, 4, 48⟩,
  ⟨447, 2, 4, 4, 48⟩,
  ⟨447, 4, 4, 4, 48⟩,
  ⟨447, 5, 4, 6, 74⟩,
  ⟨447, 8, 4, 4, 48⟩,
  ⟨447, 9, 4, 6, 74⟩,
  ⟨447, 10, 4, 6, 74⟩,
  ⟨447, 16, 4, 4, 48⟩,
  ⟨447, 18, 4, 6, 74⟩,
  ⟨447, 20, 4, 6, 74⟩,
  ⟨447, 32, 4, 4, 48⟩,
  ⟨447, 33, 4, 6, 74⟩,
  ⟨447, 34, 4, 6, 74⟩,
  ⟨447, 36, 4, 6, 74⟩,
  ⟨447, 37, 4, 8, 96⟩,
  ⟨447, 40, 4, 6, 74⟩,
  ⟨447, 41, 4, 8, 96⟩,
  ⟨447, 42, 4, 8, 96⟩,
  ⟨447, 48, 4, 6, 74⟩,
  ⟨447, 50, 4, 8, 96⟩,
  ⟨447, 52, 4, 8, 96⟩,
  ⟨447, 128, 4, 4, 48⟩,
  ⟨447, 129, 4, 6, 74⟩,
  ⟨447, 130, 4, 6, 74⟩,
  ⟨447, 132, 4, 6, 74⟩,
  ⟨447, 133, 4, 8, 96⟩,
  ⟨447, 136, 4, 6, 74⟩,
  ⟨447, 137, 4, 8, 96⟩,
  ⟨447, 138, 4, 8, 96⟩,
  ⟨447, 144, 4, 6, 74⟩,
  ⟨447, 146, 4, 8, 96⟩,
  ⟨447, 148, 4, 8, 96⟩,
  ⟨447, 160, 4, 6, 74⟩,
  ⟨447, 161, 4, 8, 96⟩,
  ⟨447, 162, 4, 8, 96⟩,
  ⟨447, 164, 4, 8, 96⟩,
  ⟨447, 165, 4, 10, 114⟩,
  ⟨447, 168, 4, 8, 96⟩,
  ⟨447, 169, 4, 10, 114⟩,
  ⟨447, 170, 4, 10, 114⟩,
  ⟨447, 176, 4, 8, 96⟩,
  ⟨447, 178, 4, 10, 114⟩,
  ⟨447, 180, 4, 10, 114⟩,
  ⟨447, 256, 4, 4, 48⟩,
  ⟨447, 257, 4, 6, 74⟩,
  ⟨447, 258, 4, 6, 74⟩,
  ⟨447, 260, 4, 6, 74⟩,
  ⟨447, 261, 4, 8, 96⟩,
  ⟨447, 264, 4, 6, 74⟩,
  ⟨447, 265, 4, 8, 96⟩,
  ⟨447, 266, 4, 8, 96⟩,
  ⟨447, 272, 4, 6, 74⟩,
  ⟨447, 274, 4, 8, 96⟩,
  ⟨447, 276, 4, 8, 96⟩,
  ⟨447, 288, 4, 6, 74⟩,
  ⟨447, 289, 4, 8, 96⟩,
  ⟨447, 290, 4, 8, 96⟩,
  ⟨447, 292, 4, 8, 96⟩,
  ⟨447, 293, 4, 10, 114⟩,
  ⟨447, 296, 4, 8, 96⟩,
  ⟨447, 297, 4, 10, 114⟩,
  ⟨447, 298, 4, 10, 114⟩,
  ⟨447, 304, 4, 8, 96⟩,
  ⟨447, 306, 4, 10, 114⟩,
  ⟨447, 308, 4, 10, 114⟩,
  ⟨447, 384, 4, 6, 74⟩,
  ⟨447, 385, 4, 8, 96⟩,
  ⟨447, 386, 4, 8, 96⟩,
  ⟨447, 388, 4, 8, 96⟩,
  ⟨447, 389, 4, 10, 114⟩,
  ⟨447, 392, 4, 8, 96⟩,
  ⟨447, 393, 4, 10, 114⟩,
  ⟨447, 394, 4, 10, 114⟩,
  ⟨447, 400, 4, 8, 96⟩,
  ⟨447, 402, 4, 10, 114⟩,
  ⟨447, 404, 4, 10, 114⟩,
  ⟨447, 416, 4, 8, 96⟩,
  ⟨447, 417, 4, 10, 114⟩,
  ⟨447, 418, 4, 10, 114⟩,
  ⟨447, 420, 4, 10, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange447J0Keys : erdos1011PriceS10A7L5EdgeRange447J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange447J0Domain 447 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange447J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange447J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange447J0 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange447J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange447J0Keys erdos1011PriceS10A7L5EdgeRange447J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange447J0
