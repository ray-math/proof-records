import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange501J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (421 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange501J1Table : List Erdos1011PriceWitness := [
  ⟨501, 421, 2, 10, 82⟩,
  ⟨501, 432, 2, 8, 76⟩,
  ⟨501, 436, 2, 10, 82⟩,
  ⟨501, 448, 2, 8, 68⟩,
  ⟨501, 449, 2, 8, 76⟩,
  ⟨501, 452, 2, 8, 76⟩,
  ⟨501, 453, 2, 10, 82⟩,
  ⟨501, 464, 2, 8, 76⟩,
  ⟨501, 468, 2, 10, 82⟩,
  ⟨501, 480, 1, 10, 69⟩,
  ⟨501, 481, 0, 10, 72⟩,
  ⟨501, 484, 0, 10, 72⟩,
  ⟨501, 485, 0, 10, 76⟩,
  ⟨501, 496, 0, 10, 72⟩,
  ⟨501, 500, 0, 10, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange501J1Keys : erdos1011PriceS9A6L5EdgeRange501J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange501J1Domain 501 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange501J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange501J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange501J1 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 421 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange501J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange501J1Keys erdos1011PriceS9A6L5EdgeRange501J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange501J1
