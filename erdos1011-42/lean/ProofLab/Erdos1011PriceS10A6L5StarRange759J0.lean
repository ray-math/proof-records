import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange759J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A6L5StarRange759J0Table : List Erdos1011PriceWitness := [
  ⟨759, 1, 4, 4, 44⟩,
  ⟨759, 2, 4, 4, 44⟩,
  ⟨759, 4, 4, 2, 44⟩,
  ⟨759, 5, 4, 4, 70⟩,
  ⟨759, 16, 4, 2, 44⟩,
  ⟨759, 18, 4, 4, 70⟩,
  ⟨759, 20, 4, 4, 70⟩,
  ⟨759, 32, 4, 4, 44⟩,
  ⟨759, 33, 4, 6, 70⟩,
  ⟨759, 34, 4, 6, 70⟩,
  ⟨759, 36, 4, 4, 70⟩,
  ⟨759, 37, 4, 6, 90⟩,
  ⟨759, 48, 4, 4, 70⟩,
  ⟨759, 50, 4, 6, 90⟩,
  ⟨759, 52, 4, 6, 90⟩,
  ⟨759, 64, 4, 4, 44⟩,
  ⟨759, 65, 4, 6, 70⟩,
  ⟨759, 66, 4, 6, 70⟩,
  ⟨759, 68, 4, 4, 70⟩,
  ⟨759, 69, 4, 6, 90⟩,
  ⟨759, 80, 4, 4, 70⟩,
  ⟨759, 82, 4, 6, 90⟩,
  ⟨759, 84, 4, 6, 90⟩,
  ⟨759, 96, 4, 6, 70⟩,
  ⟨759, 97, 4, 8, 92⟩,
  ⟨759, 98, 4, 8, 92⟩,
  ⟨759, 100, 4, 6, 90⟩,
  ⟨759, 101, 4, 8, 106⟩,
  ⟨759, 112, 4, 6, 90⟩,
  ⟨759, 114, 4, 8, 106⟩,
  ⟨759, 116, 4, 8, 106⟩,
  ⟨759, 128, 4, 4, 44⟩,
  ⟨759, 129, 4, 6, 70⟩,
  ⟨759, 130, 4, 6, 70⟩,
  ⟨759, 132, 4, 4, 70⟩,
  ⟨759, 133, 4, 6, 90⟩,
  ⟨759, 144, 4, 4, 70⟩,
  ⟨759, 146, 4, 6, 90⟩,
  ⟨759, 148, 4, 6, 90⟩,
  ⟨759, 160, 4, 6, 70⟩,
  ⟨759, 161, 4, 8, 92⟩,
  ⟨759, 162, 4, 8, 92⟩,
  ⟨759, 164, 4, 6, 90⟩,
  ⟨759, 165, 4, 8, 106⟩,
  ⟨759, 176, 4, 6, 90⟩,
  ⟨759, 178, 4, 8, 106⟩,
  ⟨759, 180, 4, 8, 106⟩,
  ⟨759, 192, 4, 6, 70⟩,
  ⟨759, 193, 4, 8, 92⟩,
  ⟨759, 194, 4, 8, 92⟩,
  ⟨759, 196, 4, 6, 90⟩,
  ⟨759, 197, 4, 8, 106⟩,
  ⟨759, 208, 4, 6, 90⟩,
  ⟨759, 210, 4, 8, 106⟩,
  ⟨759, 212, 4, 8, 106⟩,
  ⟨759, 224, 4, 8, 92⟩,
  ⟨759, 225, 3, 10, 104⟩,
  ⟨759, 226, 3, 10, 104⟩,
  ⟨759, 228, 3, 9, 106⟩,
  ⟨759, 229, 3, 10, 112⟩,
  ⟨759, 240, 3, 9, 106⟩,
  ⟨759, 242, 3, 10, 112⟩,
  ⟨759, 244, 3, 10, 116⟩,
  ⟨759, 512, 4, 4, 44⟩,
  ⟨759, 513, 4, 6, 70⟩,
  ⟨759, 514, 4, 6, 70⟩,
  ⟨759, 516, 4, 4, 70⟩,
  ⟨759, 517, 4, 6, 90⟩,
  ⟨759, 528, 4, 4, 70⟩,
  ⟨759, 530, 4, 6, 90⟩,
  ⟨759, 532, 4, 6, 90⟩,
  ⟨759, 544, 4, 6, 70⟩,
  ⟨759, 545, 4, 8, 92⟩,
  ⟨759, 546, 4, 8, 92⟩,
  ⟨759, 548, 4, 6, 90⟩,
  ⟨759, 549, 4, 8, 106⟩,
  ⟨759, 560, 4, 6, 90⟩,
  ⟨759, 562, 4, 8, 106⟩,
  ⟨759, 564, 4, 8, 106⟩,
  ⟨759, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange759J0Keys : erdos1011PriceS10A6L5StarRange759J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange759J0Domain 759 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange759J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange759J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange759J0 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange759J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange759J0Keys erdos1011PriceS10A6L5StarRange759J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange759J0
