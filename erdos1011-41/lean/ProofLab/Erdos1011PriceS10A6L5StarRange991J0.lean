import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange991J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 453))
def erdos1011PriceS10A6L5StarRange991J0Table : List Erdos1011PriceWitness := [
  ⟨991, 1, 3, 3, 36⟩,
  ⟨991, 2, 3, 3, 36⟩,
  ⟨991, 4, 3, 3, 36⟩,
  ⟨991, 5, 3, 5, 60⟩,
  ⟨991, 8, 3, 3, 36⟩,
  ⟨991, 9, 3, 5, 60⟩,
  ⟨991, 10, 3, 5, 60⟩,
  ⟨991, 16, 3, 3, 36⟩,
  ⟨991, 18, 3, 5, 60⟩,
  ⟨991, 20, 3, 5, 60⟩,
  ⟨991, 64, 3, 3, 36⟩,
  ⟨991, 65, 3, 5, 60⟩,
  ⟨991, 66, 3, 5, 60⟩,
  ⟨991, 68, 3, 5, 60⟩,
  ⟨991, 69, 3, 7, 82⟩,
  ⟨991, 72, 3, 5, 60⟩,
  ⟨991, 73, 3, 7, 82⟩,
  ⟨991, 74, 3, 7, 82⟩,
  ⟨991, 80, 3, 5, 60⟩,
  ⟨991, 82, 3, 7, 82⟩,
  ⟨991, 84, 3, 7, 82⟩,
  ⟨991, 128, 3, 3, 36⟩,
  ⟨991, 129, 3, 5, 60⟩,
  ⟨991, 130, 3, 5, 60⟩,
  ⟨991, 132, 3, 5, 60⟩,
  ⟨991, 133, 3, 7, 82⟩,
  ⟨991, 136, 3, 5, 60⟩,
  ⟨991, 137, 3, 7, 82⟩,
  ⟨991, 138, 3, 7, 82⟩,
  ⟨991, 144, 3, 5, 60⟩,
  ⟨991, 146, 3, 7, 82⟩,
  ⟨991, 148, 3, 7, 82⟩,
  ⟨991, 192, 3, 5, 60⟩,
  ⟨991, 193, 3, 7, 82⟩,
  ⟨991, 194, 3, 7, 82⟩,
  ⟨991, 196, 3, 7, 82⟩,
  ⟨991, 197, 3, 8, 101⟩,
  ⟨991, 200, 3, 7, 82⟩,
  ⟨991, 201, 3, 8, 101⟩,
  ⟨991, 202, 3, 8, 101⟩,
  ⟨991, 208, 3, 7, 82⟩,
  ⟨991, 210, 3, 8, 101⟩,
  ⟨991, 212, 3, 8, 101⟩,
  ⟨991, 256, 3, 3, 36⟩,
  ⟨991, 257, 3, 5, 60⟩,
  ⟨991, 258, 3, 5, 60⟩,
  ⟨991, 260, 3, 5, 60⟩,
  ⟨991, 261, 3, 7, 82⟩,
  ⟨991, 264, 3, 5, 60⟩,
  ⟨991, 265, 3, 7, 82⟩,
  ⟨991, 266, 3, 7, 82⟩,
  ⟨991, 272, 3, 5, 60⟩,
  ⟨991, 274, 3, 7, 82⟩,
  ⟨991, 276, 3, 7, 82⟩,
  ⟨991, 320, 3, 5, 60⟩,
  ⟨991, 321, 3, 7, 82⟩,
  ⟨991, 322, 3, 7, 82⟩,
  ⟨991, 324, 3, 7, 82⟩,
  ⟨991, 325, 3, 8, 101⟩,
  ⟨991, 328, 3, 7, 82⟩,
  ⟨991, 329, 3, 8, 101⟩,
  ⟨991, 330, 3, 8, 101⟩,
  ⟨991, 336, 3, 7, 82⟩,
  ⟨991, 338, 3, 8, 101⟩,
  ⟨991, 340, 3, 8, 101⟩,
  ⟨991, 384, 3, 5, 60⟩,
  ⟨991, 385, 3, 7, 82⟩,
  ⟨991, 386, 3, 7, 82⟩,
  ⟨991, 388, 3, 7, 82⟩,
  ⟨991, 389, 3, 8, 101⟩,
  ⟨991, 392, 3, 7, 82⟩,
  ⟨991, 393, 3, 8, 101⟩,
  ⟨991, 394, 3, 8, 101⟩,
  ⟨991, 400, 3, 7, 82⟩,
  ⟨991, 402, 3, 8, 101⟩,
  ⟨991, 404, 3, 8, 101⟩,
  ⟨991, 448, 3, 7, 82⟩,
  ⟨991, 449, 3, 8, 102⟩,
  ⟨991, 450, 3, 8, 102⟩,
  ⟨991, 452, 3, 8, 102⟩]

theorem erdos1011PriceS10A6L5StarRange991J0Keys : erdos1011PriceS10A6L5StarRange991J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange991J0Domain 991 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange991J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange991J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange991J0 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 453)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange991J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange991J0Keys erdos1011PriceS10A6L5StarRange991J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange991J0
