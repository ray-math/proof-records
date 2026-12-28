import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange502J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 432))
def erdos1011PriceS10A6L5StarRange502J0Table : List Erdos1011PriceWitness := [
  ⟨502, 2, 6, 4, 50⟩,
  ⟨502, 4, 6, 4, 50⟩,
  ⟨502, 16, 6, 2, 48⟩,
  ⟨502, 18, 6, 4, 80⟩,
  ⟨502, 20, 6, 4, 80⟩,
  ⟨502, 32, 6, 6, 50⟩,
  ⟨502, 34, 6, 6, 82⟩,
  ⟨502, 36, 6, 6, 82⟩,
  ⟨502, 48, 6, 6, 80⟩,
  ⟨502, 50, 6, 6, 102⟩,
  ⟨502, 52, 6, 6, 102⟩,
  ⟨502, 64, 6, 6, 50⟩,
  ⟨502, 66, 6, 6, 82⟩,
  ⟨502, 68, 6, 6, 82⟩,
  ⟨502, 80, 6, 6, 80⟩,
  ⟨502, 82, 6, 6, 102⟩,
  ⟨502, 84, 6, 6, 102⟩,
  ⟨502, 96, 5, 8, 82⟩,
  ⟨502, 98, 4, 8, 100⟩,
  ⟨502, 100, 4, 8, 100⟩,
  ⟨502, 112, 4, 8, 100⟩,
  ⟨502, 114, 4, 8, 110⟩,
  ⟨502, 116, 4, 8, 110⟩,
  ⟨502, 128, 6, 6, 50⟩,
  ⟨502, 130, 6, 6, 82⟩,
  ⟨502, 132, 6, 6, 82⟩,
  ⟨502, 144, 6, 6, 80⟩,
  ⟨502, 146, 6, 6, 102⟩,
  ⟨502, 148, 6, 6, 102⟩,
  ⟨502, 160, 5, 8, 82⟩,
  ⟨502, 162, 4, 8, 100⟩,
  ⟨502, 164, 4, 8, 100⟩,
  ⟨502, 176, 4, 8, 100⟩,
  ⟨502, 178, 4, 8, 110⟩,
  ⟨502, 180, 4, 8, 110⟩,
  ⟨502, 192, 5, 8, 82⟩,
  ⟨502, 194, 4, 8, 100⟩,
  ⟨502, 196, 4, 8, 100⟩,
  ⟨502, 208, 4, 8, 100⟩,
  ⟨502, 210, 4, 8, 110⟩,
  ⟨502, 212, 4, 8, 110⟩,
  ⟨502, 224, 4, 10, 94⟩,
  ⟨502, 226, 4, 10, 104⟩,
  ⟨502, 228, 4, 10, 104⟩,
  ⟨502, 240, 4, 10, 104⟩,
  ⟨502, 242, 4, 10, 108⟩,
  ⟨502, 244, 4, 10, 108⟩,
  ⟨502, 256, 6, 6, 50⟩,
  ⟨502, 258, 6, 6, 82⟩,
  ⟨502, 260, 6, 6, 82⟩,
  ⟨502, 272, 6, 6, 80⟩,
  ⟨502, 274, 6, 6, 102⟩,
  ⟨502, 276, 6, 6, 102⟩,
  ⟨502, 288, 5, 8, 82⟩,
  ⟨502, 290, 4, 8, 100⟩,
  ⟨502, 292, 4, 8, 100⟩,
  ⟨502, 304, 4, 8, 100⟩,
  ⟨502, 306, 4, 8, 110⟩,
  ⟨502, 308, 4, 8, 110⟩,
  ⟨502, 320, 5, 8, 82⟩,
  ⟨502, 322, 4, 8, 100⟩,
  ⟨502, 324, 4, 8, 100⟩,
  ⟨502, 336, 4, 8, 100⟩,
  ⟨502, 338, 4, 8, 110⟩,
  ⟨502, 340, 4, 8, 110⟩,
  ⟨502, 352, 4, 10, 94⟩,
  ⟨502, 354, 4, 10, 104⟩,
  ⟨502, 356, 4, 10, 104⟩,
  ⟨502, 368, 4, 10, 104⟩,
  ⟨502, 370, 4, 10, 108⟩,
  ⟨502, 372, 4, 10, 108⟩,
  ⟨502, 384, 5, 8, 82⟩,
  ⟨502, 386, 4, 8, 100⟩,
  ⟨502, 388, 4, 8, 100⟩,
  ⟨502, 400, 4, 8, 100⟩,
  ⟨502, 402, 4, 8, 110⟩,
  ⟨502, 404, 4, 8, 110⟩,
  ⟨502, 416, 4, 10, 94⟩,
  ⟨502, 418, 4, 10, 104⟩,
  ⟨502, 420, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L5StarRange502J0Keys : erdos1011PriceS10A6L5StarRange502J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange502J0Domain 502 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange502J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange502J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange502J0 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 432)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange502J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange502J0Keys erdos1011PriceS10A6L5StarRange502J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange502J0
