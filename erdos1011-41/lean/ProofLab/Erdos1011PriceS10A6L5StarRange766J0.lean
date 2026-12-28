import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange766J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 578))
def erdos1011PriceS10A6L5StarRange766J0Table : List Erdos1011PriceWitness := [
  ⟨766, 2, 4, 2, 44⟩,
  ⟨766, 4, 4, 4, 44⟩,
  ⟨766, 8, 4, 4, 44⟩,
  ⟨766, 10, 4, 4, 70⟩,
  ⟨766, 16, 4, 2, 44⟩,
  ⟨766, 18, 4, 4, 70⟩,
  ⟨766, 20, 4, 4, 70⟩,
  ⟨766, 32, 4, 4, 44⟩,
  ⟨766, 34, 4, 4, 70⟩,
  ⟨766, 36, 4, 6, 70⟩,
  ⟨766, 40, 4, 6, 70⟩,
  ⟨766, 42, 4, 6, 90⟩,
  ⟨766, 48, 4, 4, 70⟩,
  ⟨766, 50, 4, 6, 90⟩,
  ⟨766, 52, 4, 6, 90⟩,
  ⟨766, 64, 4, 4, 44⟩,
  ⟨766, 66, 4, 4, 70⟩,
  ⟨766, 68, 4, 6, 70⟩,
  ⟨766, 72, 4, 6, 70⟩,
  ⟨766, 74, 4, 6, 90⟩,
  ⟨766, 80, 4, 4, 70⟩,
  ⟨766, 82, 4, 6, 90⟩,
  ⟨766, 84, 4, 6, 90⟩,
  ⟨766, 96, 4, 6, 70⟩,
  ⟨766, 98, 4, 6, 90⟩,
  ⟨766, 100, 4, 8, 92⟩,
  ⟨766, 104, 4, 8, 92⟩,
  ⟨766, 106, 4, 8, 106⟩,
  ⟨766, 112, 4, 6, 90⟩,
  ⟨766, 114, 4, 8, 106⟩,
  ⟨766, 116, 4, 8, 106⟩,
  ⟨766, 128, 4, 4, 44⟩,
  ⟨766, 130, 4, 4, 70⟩,
  ⟨766, 132, 4, 6, 70⟩,
  ⟨766, 136, 4, 6, 70⟩,
  ⟨766, 138, 4, 6, 90⟩,
  ⟨766, 144, 4, 4, 70⟩,
  ⟨766, 146, 4, 6, 90⟩,
  ⟨766, 148, 4, 6, 90⟩,
  ⟨766, 160, 4, 6, 70⟩,
  ⟨766, 162, 4, 6, 90⟩,
  ⟨766, 164, 4, 8, 92⟩,
  ⟨766, 168, 4, 8, 92⟩,
  ⟨766, 170, 4, 8, 106⟩,
  ⟨766, 176, 4, 6, 90⟩,
  ⟨766, 178, 4, 8, 106⟩,
  ⟨766, 180, 4, 8, 106⟩,
  ⟨766, 192, 4, 6, 70⟩,
  ⟨766, 194, 4, 6, 90⟩,
  ⟨766, 196, 4, 8, 92⟩,
  ⟨766, 200, 4, 8, 92⟩,
  ⟨766, 202, 4, 8, 106⟩,
  ⟨766, 208, 4, 6, 90⟩,
  ⟨766, 210, 4, 8, 106⟩,
  ⟨766, 212, 4, 8, 106⟩,
  ⟨766, 224, 4, 8, 92⟩,
  ⟨766, 226, 3, 9, 106⟩,
  ⟨766, 228, 3, 10, 104⟩,
  ⟨766, 232, 3, 10, 104⟩,
  ⟨766, 234, 3, 10, 112⟩,
  ⟨766, 240, 3, 9, 106⟩,
  ⟨766, 242, 3, 10, 116⟩,
  ⟨766, 244, 3, 10, 112⟩,
  ⟨766, 512, 4, 4, 44⟩,
  ⟨766, 514, 4, 4, 70⟩,
  ⟨766, 516, 4, 6, 70⟩,
  ⟨766, 520, 4, 6, 70⟩,
  ⟨766, 522, 4, 6, 90⟩,
  ⟨766, 528, 4, 4, 70⟩,
  ⟨766, 530, 4, 6, 90⟩,
  ⟨766, 532, 4, 6, 90⟩,
  ⟨766, 544, 4, 6, 70⟩,
  ⟨766, 546, 4, 6, 90⟩,
  ⟨766, 548, 4, 8, 92⟩,
  ⟨766, 552, 4, 8, 92⟩,
  ⟨766, 554, 4, 8, 106⟩,
  ⟨766, 560, 4, 6, 90⟩,
  ⟨766, 562, 4, 8, 106⟩,
  ⟨766, 564, 4, 8, 106⟩,
  ⟨766, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange766J0Keys : erdos1011PriceS10A6L5StarRange766J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange766J0Domain 766 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange766J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange766J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange766J0 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 578)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange766J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange766J0Keys erdos1011PriceS10A6L5StarRange766J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange766J0
