import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange987J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L5StarRange987J0Table : List Erdos1011PriceWitness := [
  ⟨987, 1, 4, 4, 44⟩,
  ⟨987, 2, 4, 2, 44⟩,
  ⟨987, 8, 4, 2, 44⟩,
  ⟨987, 9, 4, 4, 70⟩,
  ⟨987, 10, 4, 4, 70⟩,
  ⟨987, 16, 4, 4, 44⟩,
  ⟨987, 18, 4, 4, 70⟩,
  ⟨987, 64, 4, 4, 44⟩,
  ⟨987, 65, 4, 6, 70⟩,
  ⟨987, 66, 4, 4, 70⟩,
  ⟨987, 72, 4, 4, 70⟩,
  ⟨987, 73, 4, 6, 90⟩,
  ⟨987, 74, 4, 6, 90⟩,
  ⟨987, 80, 4, 6, 70⟩,
  ⟨987, 82, 4, 6, 90⟩,
  ⟨987, 128, 4, 4, 44⟩,
  ⟨987, 129, 4, 6, 70⟩,
  ⟨987, 130, 4, 4, 70⟩,
  ⟨987, 136, 4, 4, 70⟩,
  ⟨987, 137, 4, 6, 90⟩,
  ⟨987, 138, 4, 6, 90⟩,
  ⟨987, 144, 4, 6, 70⟩,
  ⟨987, 146, 4, 6, 90⟩,
  ⟨987, 192, 4, 6, 70⟩,
  ⟨987, 193, 4, 8, 92⟩,
  ⟨987, 194, 4, 6, 90⟩,
  ⟨987, 200, 4, 6, 90⟩,
  ⟨987, 201, 4, 8, 106⟩,
  ⟨987, 202, 4, 8, 106⟩,
  ⟨987, 208, 4, 8, 92⟩,
  ⟨987, 210, 4, 8, 106⟩,
  ⟨987, 256, 4, 4, 44⟩,
  ⟨987, 257, 4, 6, 70⟩,
  ⟨987, 258, 4, 4, 70⟩,
  ⟨987, 264, 4, 4, 70⟩,
  ⟨987, 265, 4, 6, 90⟩,
  ⟨987, 266, 4, 6, 90⟩,
  ⟨987, 272, 4, 6, 70⟩,
  ⟨987, 274, 4, 6, 90⟩,
  ⟨987, 320, 4, 6, 70⟩,
  ⟨987, 321, 4, 8, 92⟩,
  ⟨987, 322, 4, 6, 90⟩,
  ⟨987, 328, 4, 6, 90⟩,
  ⟨987, 329, 4, 8, 106⟩,
  ⟨987, 330, 4, 8, 106⟩,
  ⟨987, 336, 4, 8, 92⟩,
  ⟨987, 338, 4, 8, 106⟩,
  ⟨987, 384, 4, 6, 70⟩,
  ⟨987, 385, 4, 8, 92⟩,
  ⟨987, 386, 4, 6, 90⟩,
  ⟨987, 392, 4, 6, 90⟩,
  ⟨987, 393, 4, 8, 106⟩,
  ⟨987, 394, 4, 8, 106⟩,
  ⟨987, 400, 4, 8, 92⟩,
  ⟨987, 402, 4, 8, 106⟩,
  ⟨987, 448, 4, 8, 92⟩,
  ⟨987, 449, 3, 10, 104⟩,
  ⟨987, 450, 3, 9, 106⟩,
  ⟨987, 456, 3, 9, 106⟩,
  ⟨987, 457, 3, 10, 112⟩,
  ⟨987, 458, 3, 10, 116⟩,
  ⟨987, 464, 3, 10, 104⟩,
  ⟨987, 466, 3, 10, 112⟩,
  ⟨987, 512, 4, 4, 44⟩,
  ⟨987, 513, 4, 6, 70⟩,
  ⟨987, 514, 4, 4, 70⟩,
  ⟨987, 520, 4, 4, 70⟩,
  ⟨987, 521, 4, 6, 90⟩,
  ⟨987, 522, 4, 6, 90⟩,
  ⟨987, 528, 4, 6, 70⟩,
  ⟨987, 530, 4, 6, 90⟩,
  ⟨987, 576, 4, 6, 70⟩,
  ⟨987, 577, 4, 8, 92⟩,
  ⟨987, 578, 4, 6, 90⟩,
  ⟨987, 584, 4, 6, 90⟩,
  ⟨987, 585, 4, 8, 106⟩,
  ⟨987, 586, 4, 8, 106⟩,
  ⟨987, 592, 4, 8, 92⟩,
  ⟨987, 594, 4, 8, 106⟩,
  ⟨987, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange987J0Keys : erdos1011PriceS10A6L5StarRange987J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange987J0Domain 987 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange987J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange987J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange987J0 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange987J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange987J0Keys erdos1011PriceS10A6L5StarRange987J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange987J0
