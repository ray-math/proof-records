import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange763J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A6L5StarRange763J0Table : List Erdos1011PriceWitness := [
  ⟨763, 1, 4, 4, 44⟩,
  ⟨763, 2, 4, 2, 44⟩,
  ⟨763, 8, 4, 2, 44⟩,
  ⟨763, 9, 4, 4, 70⟩,
  ⟨763, 10, 4, 4, 70⟩,
  ⟨763, 16, 4, 4, 44⟩,
  ⟨763, 18, 4, 4, 70⟩,
  ⟨763, 32, 4, 4, 44⟩,
  ⟨763, 33, 4, 6, 70⟩,
  ⟨763, 34, 4, 4, 70⟩,
  ⟨763, 40, 4, 4, 70⟩,
  ⟨763, 41, 4, 6, 90⟩,
  ⟨763, 42, 4, 6, 90⟩,
  ⟨763, 48, 4, 6, 70⟩,
  ⟨763, 50, 4, 6, 90⟩,
  ⟨763, 64, 4, 4, 44⟩,
  ⟨763, 65, 4, 6, 70⟩,
  ⟨763, 66, 4, 4, 70⟩,
  ⟨763, 72, 4, 4, 70⟩,
  ⟨763, 73, 4, 6, 90⟩,
  ⟨763, 74, 4, 6, 90⟩,
  ⟨763, 80, 4, 6, 70⟩,
  ⟨763, 82, 4, 6, 90⟩,
  ⟨763, 96, 4, 6, 70⟩,
  ⟨763, 97, 4, 8, 92⟩,
  ⟨763, 98, 4, 6, 90⟩,
  ⟨763, 104, 4, 6, 90⟩,
  ⟨763, 105, 4, 8, 106⟩,
  ⟨763, 106, 4, 8, 106⟩,
  ⟨763, 112, 4, 8, 92⟩,
  ⟨763, 114, 4, 8, 106⟩,
  ⟨763, 128, 4, 4, 44⟩,
  ⟨763, 129, 4, 6, 70⟩,
  ⟨763, 130, 4, 4, 70⟩,
  ⟨763, 136, 4, 4, 70⟩,
  ⟨763, 137, 4, 6, 90⟩,
  ⟨763, 138, 4, 6, 90⟩,
  ⟨763, 144, 4, 6, 70⟩,
  ⟨763, 146, 4, 6, 90⟩,
  ⟨763, 160, 4, 6, 70⟩,
  ⟨763, 161, 4, 8, 92⟩,
  ⟨763, 162, 4, 6, 90⟩,
  ⟨763, 168, 4, 6, 90⟩,
  ⟨763, 169, 4, 8, 106⟩,
  ⟨763, 170, 4, 8, 106⟩,
  ⟨763, 176, 4, 8, 92⟩,
  ⟨763, 178, 4, 8, 106⟩,
  ⟨763, 192, 4, 6, 70⟩,
  ⟨763, 193, 4, 8, 92⟩,
  ⟨763, 194, 4, 6, 90⟩,
  ⟨763, 200, 4, 6, 90⟩,
  ⟨763, 201, 4, 8, 106⟩,
  ⟨763, 202, 4, 8, 106⟩,
  ⟨763, 208, 4, 8, 92⟩,
  ⟨763, 210, 4, 8, 106⟩,
  ⟨763, 224, 4, 8, 92⟩,
  ⟨763, 225, 3, 10, 104⟩,
  ⟨763, 226, 3, 9, 106⟩,
  ⟨763, 232, 3, 9, 106⟩,
  ⟨763, 233, 3, 10, 112⟩,
  ⟨763, 234, 3, 10, 116⟩,
  ⟨763, 240, 3, 10, 104⟩,
  ⟨763, 242, 3, 10, 112⟩,
  ⟨763, 512, 4, 4, 44⟩,
  ⟨763, 513, 4, 6, 70⟩,
  ⟨763, 514, 4, 4, 70⟩,
  ⟨763, 520, 4, 4, 70⟩,
  ⟨763, 521, 4, 6, 90⟩,
  ⟨763, 522, 4, 6, 90⟩,
  ⟨763, 528, 4, 6, 70⟩,
  ⟨763, 530, 4, 6, 90⟩,
  ⟨763, 544, 4, 6, 70⟩,
  ⟨763, 545, 4, 8, 92⟩,
  ⟨763, 546, 4, 6, 90⟩,
  ⟨763, 552, 4, 6, 90⟩,
  ⟨763, 553, 4, 8, 106⟩,
  ⟨763, 554, 4, 8, 106⟩,
  ⟨763, 560, 4, 8, 92⟩,
  ⟨763, 562, 4, 8, 106⟩,
  ⟨763, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange763J0Keys : erdos1011PriceS10A6L5StarRange763J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange763J0Domain 763 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange763J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange763J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange763J0 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange763J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange763J0Keys erdos1011PriceS10A6L5StarRange763J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange763J0
