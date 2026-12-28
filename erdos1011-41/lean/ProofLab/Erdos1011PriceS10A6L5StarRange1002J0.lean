import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1002J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A6L5StarRange1002J0Table : List Erdos1011PriceWitness := [
  ⟨1002, 2, 6, 2, 40⟩,
  ⟨1002, 8, 6, 2, 40⟩,
  ⟨1002, 10, 4, 4, 68⟩,
  ⟨1002, 32, 6, 6, 42⟩,
  ⟨1002, 34, 4, 6, 68⟩,
  ⟨1002, 40, 4, 6, 68⟩,
  ⟨1002, 42, 4, 6, 82⟩,
  ⟨1002, 64, 6, 6, 42⟩,
  ⟨1002, 66, 4, 6, 68⟩,
  ⟨1002, 72, 4, 6, 68⟩,
  ⟨1002, 74, 4, 6, 82⟩,
  ⟨1002, 96, 4, 6, 68⟩,
  ⟨1002, 98, 4, 6, 84⟩,
  ⟨1002, 104, 4, 6, 84⟩,
  ⟨1002, 106, 4, 8, 92⟩,
  ⟨1002, 128, 6, 6, 42⟩,
  ⟨1002, 130, 4, 6, 68⟩,
  ⟨1002, 136, 4, 6, 68⟩,
  ⟨1002, 138, 4, 6, 82⟩,
  ⟨1002, 160, 4, 6, 68⟩,
  ⟨1002, 162, 4, 6, 84⟩,
  ⟨1002, 168, 4, 6, 84⟩,
  ⟨1002, 170, 4, 8, 92⟩,
  ⟨1002, 192, 4, 6, 68⟩,
  ⟨1002, 194, 4, 6, 84⟩,
  ⟨1002, 200, 4, 6, 84⟩,
  ⟨1002, 202, 4, 8, 92⟩,
  ⟨1002, 224, 4, 8, 84⟩,
  ⟨1002, 226, 4, 8, 94⟩,
  ⟨1002, 232, 4, 8, 94⟩,
  ⟨1002, 234, 4, 8, 98⟩,
  ⟨1002, 256, 6, 6, 42⟩,
  ⟨1002, 258, 4, 6, 68⟩,
  ⟨1002, 264, 4, 6, 68⟩,
  ⟨1002, 266, 4, 6, 82⟩,
  ⟨1002, 288, 4, 6, 68⟩,
  ⟨1002, 290, 4, 6, 84⟩,
  ⟨1002, 296, 4, 6, 84⟩,
  ⟨1002, 298, 4, 8, 92⟩,
  ⟨1002, 320, 4, 6, 68⟩,
  ⟨1002, 322, 4, 6, 84⟩,
  ⟨1002, 328, 4, 6, 84⟩,
  ⟨1002, 330, 4, 8, 92⟩,
  ⟨1002, 352, 4, 8, 84⟩,
  ⟨1002, 354, 4, 8, 94⟩,
  ⟨1002, 360, 4, 8, 94⟩,
  ⟨1002, 362, 4, 8, 98⟩,
  ⟨1002, 384, 4, 6, 68⟩,
  ⟨1002, 386, 4, 6, 84⟩,
  ⟨1002, 392, 4, 6, 84⟩,
  ⟨1002, 394, 4, 8, 92⟩,
  ⟨1002, 416, 4, 8, 84⟩,
  ⟨1002, 418, 4, 8, 94⟩,
  ⟨1002, 424, 4, 8, 94⟩,
  ⟨1002, 426, 4, 8, 98⟩,
  ⟨1002, 448, 4, 8, 84⟩,
  ⟨1002, 450, 4, 8, 94⟩,
  ⟨1002, 456, 4, 8, 94⟩,
  ⟨1002, 458, 4, 8, 98⟩,
  ⟨1002, 480, 2, 10, 90⟩,
  ⟨1002, 482, 2, 10, 94⟩,
  ⟨1002, 488, 2, 10, 94⟩,
  ⟨1002, 490, 2, 10, 96⟩,
  ⟨1002, 512, 6, 6, 42⟩,
  ⟨1002, 514, 4, 6, 68⟩,
  ⟨1002, 520, 4, 6, 68⟩,
  ⟨1002, 522, 4, 6, 82⟩,
  ⟨1002, 544, 4, 6, 68⟩,
  ⟨1002, 546, 4, 6, 84⟩,
  ⟨1002, 552, 4, 6, 84⟩,
  ⟨1002, 554, 4, 8, 92⟩,
  ⟨1002, 576, 4, 6, 68⟩,
  ⟨1002, 578, 4, 6, 84⟩,
  ⟨1002, 584, 4, 6, 84⟩,
  ⟨1002, 586, 4, 8, 92⟩,
  ⟨1002, 608, 4, 8, 84⟩,
  ⟨1002, 610, 4, 8, 94⟩,
  ⟨1002, 616, 4, 8, 94⟩,
  ⟨1002, 618, 4, 8, 98⟩,
  ⟨1002, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L5StarRange1002J0Keys : erdos1011PriceS10A6L5StarRange1002J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1002J0Domain 1002 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1002J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1002J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1002J0 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1002J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1002J0Keys erdos1011PriceS10A6L5StarRange1002J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1002J0
