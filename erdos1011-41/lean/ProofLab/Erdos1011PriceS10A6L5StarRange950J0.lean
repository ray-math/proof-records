import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange950J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 816))
def erdos1011PriceS10A6L5StarRange950J0Table : List Erdos1011PriceWitness := [
  ⟨950, 2, 6, 4, 50⟩,
  ⟨950, 4, 6, 4, 50⟩,
  ⟨950, 16, 6, 2, 48⟩,
  ⟨950, 18, 6, 4, 80⟩,
  ⟨950, 20, 6, 4, 80⟩,
  ⟨950, 32, 6, 6, 50⟩,
  ⟨950, 34, 6, 6, 82⟩,
  ⟨950, 36, 6, 6, 82⟩,
  ⟨950, 48, 6, 6, 80⟩,
  ⟨950, 50, 6, 6, 102⟩,
  ⟨950, 52, 6, 6, 102⟩,
  ⟨950, 128, 6, 6, 50⟩,
  ⟨950, 130, 6, 6, 82⟩,
  ⟨950, 132, 6, 6, 82⟩,
  ⟨950, 144, 6, 6, 80⟩,
  ⟨950, 146, 6, 6, 102⟩,
  ⟨950, 148, 6, 6, 102⟩,
  ⟨950, 160, 5, 8, 82⟩,
  ⟨950, 162, 4, 8, 100⟩,
  ⟨950, 164, 4, 8, 100⟩,
  ⟨950, 176, 4, 8, 100⟩,
  ⟨950, 178, 4, 8, 110⟩,
  ⟨950, 180, 4, 8, 110⟩,
  ⟨950, 256, 6, 6, 50⟩,
  ⟨950, 258, 6, 6, 82⟩,
  ⟨950, 260, 6, 6, 82⟩,
  ⟨950, 272, 6, 6, 80⟩,
  ⟨950, 274, 6, 6, 102⟩,
  ⟨950, 276, 6, 6, 102⟩,
  ⟨950, 288, 5, 8, 82⟩,
  ⟨950, 290, 4, 8, 100⟩,
  ⟨950, 292, 4, 8, 100⟩,
  ⟨950, 304, 4, 8, 100⟩,
  ⟨950, 306, 4, 8, 110⟩,
  ⟨950, 308, 4, 8, 110⟩,
  ⟨950, 384, 5, 8, 82⟩,
  ⟨950, 386, 4, 8, 100⟩,
  ⟨950, 388, 4, 8, 100⟩,
  ⟨950, 400, 4, 8, 100⟩,
  ⟨950, 402, 4, 8, 110⟩,
  ⟨950, 404, 4, 8, 110⟩,
  ⟨950, 416, 4, 10, 94⟩,
  ⟨950, 418, 4, 10, 104⟩,
  ⟨950, 420, 4, 10, 104⟩,
  ⟨950, 432, 4, 10, 104⟩,
  ⟨950, 434, 4, 10, 108⟩,
  ⟨950, 436, 4, 10, 108⟩,
  ⟨950, 512, 6, 6, 50⟩,
  ⟨950, 514, 6, 6, 82⟩,
  ⟨950, 516, 6, 6, 82⟩,
  ⟨950, 528, 6, 6, 80⟩,
  ⟨950, 530, 6, 6, 102⟩,
  ⟨950, 532, 6, 6, 102⟩,
  ⟨950, 544, 5, 8, 82⟩,
  ⟨950, 546, 4, 8, 100⟩,
  ⟨950, 548, 4, 8, 100⟩,
  ⟨950, 560, 4, 8, 100⟩,
  ⟨950, 562, 4, 8, 110⟩,
  ⟨950, 564, 4, 8, 110⟩,
  ⟨950, 640, 5, 8, 82⟩,
  ⟨950, 642, 4, 8, 100⟩,
  ⟨950, 644, 4, 8, 100⟩,
  ⟨950, 656, 4, 8, 100⟩,
  ⟨950, 658, 4, 8, 110⟩,
  ⟨950, 660, 4, 8, 110⟩,
  ⟨950, 672, 4, 10, 94⟩,
  ⟨950, 674, 4, 10, 104⟩,
  ⟨950, 676, 4, 10, 104⟩,
  ⟨950, 688, 4, 10, 104⟩,
  ⟨950, 690, 4, 10, 108⟩,
  ⟨950, 692, 4, 10, 108⟩,
  ⟨950, 768, 5, 8, 82⟩,
  ⟨950, 770, 4, 8, 100⟩,
  ⟨950, 772, 4, 8, 100⟩,
  ⟨950, 784, 4, 8, 100⟩,
  ⟨950, 786, 4, 8, 110⟩,
  ⟨950, 788, 4, 8, 110⟩,
  ⟨950, 800, 4, 10, 94⟩,
  ⟨950, 802, 4, 10, 104⟩,
  ⟨950, 804, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L5StarRange950J0Keys : erdos1011PriceS10A6L5StarRange950J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange950J0Domain 950 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange950J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange950J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange950J0 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 951) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 816)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange950J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange950J0Keys erdos1011PriceS10A6L5StarRange950J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange950J0
