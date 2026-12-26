import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1001J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L5StarRange1001J0Table : List Erdos1011PriceWitness := [
  ⟨1001, 1, 6, 2, 40⟩,
  ⟨1001, 8, 6, 2, 40⟩,
  ⟨1001, 9, 4, 4, 68⟩,
  ⟨1001, 32, 6, 6, 42⟩,
  ⟨1001, 33, 4, 6, 68⟩,
  ⟨1001, 40, 4, 6, 68⟩,
  ⟨1001, 41, 4, 6, 82⟩,
  ⟨1001, 64, 6, 6, 42⟩,
  ⟨1001, 65, 4, 6, 68⟩,
  ⟨1001, 72, 4, 6, 68⟩,
  ⟨1001, 73, 4, 6, 82⟩,
  ⟨1001, 96, 4, 6, 68⟩,
  ⟨1001, 97, 4, 6, 84⟩,
  ⟨1001, 104, 4, 6, 84⟩,
  ⟨1001, 105, 4, 8, 92⟩,
  ⟨1001, 128, 6, 6, 42⟩,
  ⟨1001, 129, 4, 6, 68⟩,
  ⟨1001, 136, 4, 6, 68⟩,
  ⟨1001, 137, 4, 6, 82⟩,
  ⟨1001, 160, 4, 6, 68⟩,
  ⟨1001, 161, 4, 6, 84⟩,
  ⟨1001, 168, 4, 6, 84⟩,
  ⟨1001, 169, 4, 8, 92⟩,
  ⟨1001, 192, 4, 6, 68⟩,
  ⟨1001, 193, 4, 6, 84⟩,
  ⟨1001, 200, 4, 6, 84⟩,
  ⟨1001, 201, 4, 8, 92⟩,
  ⟨1001, 224, 4, 8, 84⟩,
  ⟨1001, 225, 4, 8, 94⟩,
  ⟨1001, 232, 4, 8, 94⟩,
  ⟨1001, 233, 4, 8, 98⟩,
  ⟨1001, 256, 6, 6, 42⟩,
  ⟨1001, 257, 4, 6, 68⟩,
  ⟨1001, 264, 4, 6, 68⟩,
  ⟨1001, 265, 4, 6, 82⟩,
  ⟨1001, 288, 4, 6, 68⟩,
  ⟨1001, 289, 4, 6, 84⟩,
  ⟨1001, 296, 4, 6, 84⟩,
  ⟨1001, 297, 4, 8, 92⟩,
  ⟨1001, 320, 4, 6, 68⟩,
  ⟨1001, 321, 4, 6, 84⟩,
  ⟨1001, 328, 4, 6, 84⟩,
  ⟨1001, 329, 4, 8, 92⟩,
  ⟨1001, 352, 4, 8, 84⟩,
  ⟨1001, 353, 4, 8, 94⟩,
  ⟨1001, 360, 4, 8, 94⟩,
  ⟨1001, 361, 4, 8, 98⟩,
  ⟨1001, 384, 4, 6, 68⟩,
  ⟨1001, 385, 4, 6, 84⟩,
  ⟨1001, 392, 4, 6, 84⟩,
  ⟨1001, 393, 4, 8, 92⟩,
  ⟨1001, 416, 4, 8, 84⟩,
  ⟨1001, 417, 4, 8, 94⟩,
  ⟨1001, 424, 4, 8, 94⟩,
  ⟨1001, 425, 4, 8, 98⟩,
  ⟨1001, 448, 4, 8, 84⟩,
  ⟨1001, 449, 4, 8, 94⟩,
  ⟨1001, 456, 4, 8, 94⟩,
  ⟨1001, 457, 4, 8, 98⟩,
  ⟨1001, 480, 2, 10, 90⟩,
  ⟨1001, 481, 2, 10, 94⟩,
  ⟨1001, 488, 2, 10, 94⟩,
  ⟨1001, 489, 2, 10, 96⟩,
  ⟨1001, 512, 6, 6, 42⟩,
  ⟨1001, 513, 4, 6, 68⟩,
  ⟨1001, 520, 4, 6, 68⟩,
  ⟨1001, 521, 4, 6, 82⟩,
  ⟨1001, 544, 4, 6, 68⟩,
  ⟨1001, 545, 4, 6, 84⟩,
  ⟨1001, 552, 4, 6, 84⟩,
  ⟨1001, 553, 4, 8, 92⟩,
  ⟨1001, 576, 4, 6, 68⟩,
  ⟨1001, 577, 4, 6, 84⟩,
  ⟨1001, 584, 4, 6, 84⟩,
  ⟨1001, 585, 4, 8, 92⟩,
  ⟨1001, 608, 4, 8, 84⟩,
  ⟨1001, 609, 4, 8, 94⟩,
  ⟨1001, 616, 4, 8, 94⟩,
  ⟨1001, 617, 4, 8, 98⟩,
  ⟨1001, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L5StarRange1001J0Keys : erdos1011PriceS10A6L5StarRange1001J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1001J0Domain 1001 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1001J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1001J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1001J0 {R J : Nat}
    (hR : 1001 ≤ R ∧ R < 1002) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1001J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1001J0Keys erdos1011PriceS10A6L5StarRange1001J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1001J0
