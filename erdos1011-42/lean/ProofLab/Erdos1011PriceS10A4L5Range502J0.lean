import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range502J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A4L5Range502J0Table : List Erdos1011PriceWitness := [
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
  ⟨502, 96, 4, 8, 80⟩,
  ⟨502, 98, 4, 8, 94⟩,
  ⟨502, 100, 4, 8, 94⟩,
  ⟨502, 112, 4, 8, 96⟩,
  ⟨502, 114, 4, 8, 102⟩,
  ⟨502, 116, 4, 8, 102⟩,
  ⟨502, 128, 6, 6, 50⟩,
  ⟨502, 130, 6, 6, 82⟩,
  ⟨502, 132, 6, 6, 82⟩,
  ⟨502, 144, 6, 6, 80⟩,
  ⟨502, 146, 6, 6, 102⟩,
  ⟨502, 148, 6, 6, 102⟩,
  ⟨502, 160, 4, 8, 80⟩,
  ⟨502, 162, 4, 8, 94⟩,
  ⟨502, 164, 4, 8, 94⟩,
  ⟨502, 176, 4, 8, 96⟩,
  ⟨502, 178, 4, 8, 102⟩,
  ⟨502, 180, 4, 8, 102⟩,
  ⟨502, 192, 4, 8, 80⟩,
  ⟨502, 194, 4, 8, 94⟩,
  ⟨502, 196, 4, 8, 94⟩,
  ⟨502, 208, 4, 8, 96⟩,
  ⟨502, 210, 4, 8, 102⟩,
  ⟨502, 212, 4, 8, 102⟩,
  ⟨502, 224, 4, 8, 86⟩,
  ⟨502, 226, 4, 8, 92⟩,
  ⟨502, 228, 4, 8, 92⟩,
  ⟨502, 240, 4, 8, 94⟩,
  ⟨502, 256, 6, 6, 50⟩,
  ⟨502, 258, 6, 6, 82⟩,
  ⟨502, 260, 6, 6, 82⟩,
  ⟨502, 272, 6, 6, 80⟩,
  ⟨502, 274, 6, 6, 102⟩,
  ⟨502, 276, 6, 6, 102⟩,
  ⟨502, 288, 4, 8, 80⟩,
  ⟨502, 290, 4, 8, 94⟩,
  ⟨502, 292, 4, 8, 94⟩,
  ⟨502, 304, 4, 8, 96⟩,
  ⟨502, 306, 4, 8, 102⟩,
  ⟨502, 308, 4, 8, 102⟩,
  ⟨502, 320, 4, 8, 80⟩,
  ⟨502, 322, 4, 8, 94⟩,
  ⟨502, 324, 4, 8, 94⟩,
  ⟨502, 336, 4, 8, 96⟩,
  ⟨502, 338, 4, 8, 102⟩,
  ⟨502, 340, 4, 8, 102⟩,
  ⟨502, 352, 4, 8, 86⟩,
  ⟨502, 354, 4, 8, 92⟩,
  ⟨502, 356, 4, 8, 92⟩,
  ⟨502, 368, 4, 8, 94⟩,
  ⟨502, 384, 4, 8, 80⟩,
  ⟨502, 386, 4, 8, 94⟩,
  ⟨502, 388, 4, 8, 94⟩,
  ⟨502, 400, 4, 8, 96⟩,
  ⟨502, 402, 4, 8, 102⟩,
  ⟨502, 404, 4, 8, 102⟩,
  ⟨502, 416, 4, 8, 86⟩,
  ⟨502, 418, 4, 8, 92⟩,
  ⟨502, 420, 4, 8, 92⟩,
  ⟨502, 432, 4, 8, 94⟩,
  ⟨502, 448, 4, 8, 86⟩,
  ⟨502, 450, 4, 8, 92⟩,
  ⟨502, 452, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range502J0Keys : erdos1011PriceS10A4L5Range502J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range502J0Domain 502 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range502J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range502J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range502J0 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range502J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range502J0Keys erdos1011PriceS10A4L5Range502J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range502J0
