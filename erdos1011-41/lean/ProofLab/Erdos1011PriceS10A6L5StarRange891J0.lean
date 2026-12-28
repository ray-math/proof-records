import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange891J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A6L5StarRange891J0Table : List Erdos1011PriceWitness := [
  ⟨891, 1, 4, 4, 44⟩,
  ⟨891, 2, 4, 2, 44⟩,
  ⟨891, 8, 4, 2, 44⟩,
  ⟨891, 9, 4, 4, 70⟩,
  ⟨891, 10, 4, 4, 70⟩,
  ⟨891, 16, 4, 4, 44⟩,
  ⟨891, 18, 4, 4, 70⟩,
  ⟨891, 32, 4, 4, 44⟩,
  ⟨891, 33, 4, 6, 70⟩,
  ⟨891, 34, 4, 4, 70⟩,
  ⟨891, 40, 4, 4, 70⟩,
  ⟨891, 41, 4, 6, 90⟩,
  ⟨891, 42, 4, 6, 90⟩,
  ⟨891, 48, 4, 6, 70⟩,
  ⟨891, 50, 4, 6, 90⟩,
  ⟨891, 64, 4, 4, 44⟩,
  ⟨891, 65, 4, 6, 70⟩,
  ⟨891, 66, 4, 4, 70⟩,
  ⟨891, 72, 4, 4, 70⟩,
  ⟨891, 73, 4, 6, 90⟩,
  ⟨891, 74, 4, 6, 90⟩,
  ⟨891, 80, 4, 6, 70⟩,
  ⟨891, 82, 4, 6, 90⟩,
  ⟨891, 96, 4, 6, 70⟩,
  ⟨891, 97, 4, 8, 92⟩,
  ⟨891, 98, 4, 6, 90⟩,
  ⟨891, 104, 4, 6, 90⟩,
  ⟨891, 105, 4, 8, 106⟩,
  ⟨891, 106, 4, 8, 106⟩,
  ⟨891, 112, 4, 8, 92⟩,
  ⟨891, 114, 4, 8, 106⟩,
  ⟨891, 256, 4, 4, 44⟩,
  ⟨891, 257, 4, 6, 70⟩,
  ⟨891, 258, 4, 4, 70⟩,
  ⟨891, 264, 4, 4, 70⟩,
  ⟨891, 265, 4, 6, 90⟩,
  ⟨891, 266, 4, 6, 90⟩,
  ⟨891, 272, 4, 6, 70⟩,
  ⟨891, 274, 4, 6, 90⟩,
  ⟨891, 288, 4, 6, 70⟩,
  ⟨891, 289, 4, 8, 92⟩,
  ⟨891, 290, 4, 6, 90⟩,
  ⟨891, 296, 4, 6, 90⟩,
  ⟨891, 297, 4, 8, 106⟩,
  ⟨891, 298, 4, 8, 106⟩,
  ⟨891, 304, 4, 8, 92⟩,
  ⟨891, 306, 4, 8, 106⟩,
  ⟨891, 320, 4, 6, 70⟩,
  ⟨891, 321, 4, 8, 92⟩,
  ⟨891, 322, 4, 6, 90⟩,
  ⟨891, 328, 4, 6, 90⟩,
  ⟨891, 329, 4, 8, 106⟩,
  ⟨891, 330, 4, 8, 106⟩,
  ⟨891, 336, 4, 8, 92⟩,
  ⟨891, 338, 4, 8, 106⟩,
  ⟨891, 352, 4, 8, 92⟩,
  ⟨891, 353, 3, 10, 104⟩,
  ⟨891, 354, 3, 9, 106⟩,
  ⟨891, 360, 3, 9, 106⟩,
  ⟨891, 361, 3, 10, 112⟩,
  ⟨891, 362, 3, 10, 116⟩,
  ⟨891, 368, 3, 10, 104⟩,
  ⟨891, 370, 3, 10, 112⟩,
  ⟨891, 512, 4, 4, 44⟩,
  ⟨891, 513, 4, 6, 70⟩,
  ⟨891, 514, 4, 4, 70⟩,
  ⟨891, 520, 4, 4, 70⟩,
  ⟨891, 521, 4, 6, 90⟩,
  ⟨891, 522, 4, 6, 90⟩,
  ⟨891, 528, 4, 6, 70⟩,
  ⟨891, 530, 4, 6, 90⟩,
  ⟨891, 544, 4, 6, 70⟩,
  ⟨891, 545, 4, 8, 92⟩,
  ⟨891, 546, 4, 6, 90⟩,
  ⟨891, 552, 4, 6, 90⟩,
  ⟨891, 553, 4, 8, 106⟩,
  ⟨891, 554, 4, 8, 106⟩,
  ⟨891, 560, 4, 8, 92⟩,
  ⟨891, 562, 4, 8, 106⟩,
  ⟨891, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange891J0Keys : erdos1011PriceS10A6L5StarRange891J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange891J0Domain 891 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange891J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange891J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange891J0 {R J : Nat}
    (hR : 891 ≤ R ∧ R < 892) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange891J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange891J0Keys erdos1011PriceS10A6L5StarRange891J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange891J0
