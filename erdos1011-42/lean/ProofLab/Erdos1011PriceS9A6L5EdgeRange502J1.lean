import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange502J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (432 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange502J1Table : List Erdos1011PriceWitness := [
  ⟨502, 432, 2, 8, 76⟩,
  ⟨502, 434, 2, 10, 82⟩,
  ⟨502, 436, 2, 10, 82⟩,
  ⟨502, 448, 2, 8, 68⟩,
  ⟨502, 450, 2, 8, 76⟩,
  ⟨502, 452, 2, 8, 76⟩,
  ⟨502, 464, 2, 8, 76⟩,
  ⟨502, 466, 2, 10, 82⟩,
  ⟨502, 468, 2, 10, 82⟩,
  ⟨502, 480, 1, 10, 69⟩,
  ⟨502, 482, 0, 10, 72⟩,
  ⟨502, 484, 0, 10, 72⟩,
  ⟨502, 496, 0, 10, 72⟩,
  ⟨502, 498, 0, 10, 76⟩,
  ⟨502, 500, 0, 10, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange502J1Keys : erdos1011PriceS9A6L5EdgeRange502J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange502J1Domain 502 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange502J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange502J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange502J1 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 432 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange502J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange502J1Keys erdos1011PriceS9A6L5EdgeRange502J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange502J1
