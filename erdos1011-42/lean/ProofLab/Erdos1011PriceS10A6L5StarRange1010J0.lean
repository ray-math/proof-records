import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1010J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A6L5StarRange1010J0Table : List Erdos1011PriceWitness := [
  ⟨1010, 2, 6, 2, 40⟩,
  ⟨1010, 16, 6, 2, 40⟩,
  ⟨1010, 18, 4, 4, 68⟩,
  ⟨1010, 32, 6, 6, 42⟩,
  ⟨1010, 34, 4, 6, 68⟩,
  ⟨1010, 48, 4, 6, 68⟩,
  ⟨1010, 50, 4, 6, 82⟩,
  ⟨1010, 64, 6, 6, 42⟩,
  ⟨1010, 66, 4, 6, 68⟩,
  ⟨1010, 80, 4, 6, 68⟩,
  ⟨1010, 82, 4, 6, 82⟩,
  ⟨1010, 96, 4, 6, 68⟩,
  ⟨1010, 98, 4, 6, 84⟩,
  ⟨1010, 112, 4, 6, 84⟩,
  ⟨1010, 114, 4, 8, 92⟩,
  ⟨1010, 128, 6, 6, 42⟩,
  ⟨1010, 130, 4, 6, 68⟩,
  ⟨1010, 144, 4, 6, 68⟩,
  ⟨1010, 146, 4, 6, 82⟩,
  ⟨1010, 160, 4, 6, 68⟩,
  ⟨1010, 162, 4, 6, 84⟩,
  ⟨1010, 176, 4, 6, 84⟩,
  ⟨1010, 178, 4, 8, 92⟩,
  ⟨1010, 192, 4, 6, 68⟩,
  ⟨1010, 194, 4, 6, 84⟩,
  ⟨1010, 208, 4, 6, 84⟩,
  ⟨1010, 210, 4, 8, 92⟩,
  ⟨1010, 224, 4, 8, 84⟩,
  ⟨1010, 226, 4, 8, 94⟩,
  ⟨1010, 240, 4, 8, 94⟩,
  ⟨1010, 242, 4, 8, 98⟩,
  ⟨1010, 256, 6, 6, 42⟩,
  ⟨1010, 258, 4, 6, 68⟩,
  ⟨1010, 272, 4, 6, 68⟩,
  ⟨1010, 274, 4, 6, 82⟩,
  ⟨1010, 288, 4, 6, 68⟩,
  ⟨1010, 290, 4, 6, 84⟩,
  ⟨1010, 304, 4, 6, 84⟩,
  ⟨1010, 306, 4, 8, 92⟩,
  ⟨1010, 320, 4, 6, 68⟩,
  ⟨1010, 322, 4, 6, 84⟩,
  ⟨1010, 336, 4, 6, 84⟩,
  ⟨1010, 338, 4, 8, 92⟩,
  ⟨1010, 352, 4, 8, 84⟩,
  ⟨1010, 354, 4, 8, 94⟩,
  ⟨1010, 368, 4, 8, 94⟩,
  ⟨1010, 370, 4, 8, 98⟩,
  ⟨1010, 384, 4, 6, 68⟩,
  ⟨1010, 386, 4, 6, 84⟩,
  ⟨1010, 400, 4, 6, 84⟩,
  ⟨1010, 402, 4, 8, 92⟩,
  ⟨1010, 416, 4, 8, 84⟩,
  ⟨1010, 418, 4, 8, 94⟩,
  ⟨1010, 432, 4, 8, 94⟩,
  ⟨1010, 434, 4, 8, 98⟩,
  ⟨1010, 448, 4, 8, 84⟩,
  ⟨1010, 450, 4, 8, 94⟩,
  ⟨1010, 464, 4, 8, 94⟩,
  ⟨1010, 466, 4, 8, 98⟩,
  ⟨1010, 480, 2, 10, 90⟩,
  ⟨1010, 482, 2, 10, 94⟩,
  ⟨1010, 496, 2, 10, 94⟩,
  ⟨1010, 498, 2, 10, 96⟩,
  ⟨1010, 512, 6, 6, 42⟩,
  ⟨1010, 514, 4, 6, 68⟩,
  ⟨1010, 528, 4, 6, 68⟩,
  ⟨1010, 530, 4, 6, 82⟩,
  ⟨1010, 544, 4, 6, 68⟩,
  ⟨1010, 546, 4, 6, 84⟩,
  ⟨1010, 560, 4, 6, 84⟩,
  ⟨1010, 562, 4, 8, 92⟩,
  ⟨1010, 576, 4, 6, 68⟩,
  ⟨1010, 578, 4, 6, 84⟩,
  ⟨1010, 592, 4, 6, 84⟩,
  ⟨1010, 594, 4, 8, 92⟩,
  ⟨1010, 608, 4, 8, 84⟩,
  ⟨1010, 610, 4, 8, 94⟩,
  ⟨1010, 624, 4, 8, 94⟩,
  ⟨1010, 626, 4, 8, 98⟩,
  ⟨1010, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L5StarRange1010J0Keys : erdos1011PriceS10A6L5StarRange1010J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1010J0Domain 1010 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1010J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1010J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1010J0 {R J : Nat}
    (hR : 1010 ≤ R ∧ R < 1011) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1010J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1010J0Keys erdos1011PriceS10A6L5StarRange1010J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1010J0
