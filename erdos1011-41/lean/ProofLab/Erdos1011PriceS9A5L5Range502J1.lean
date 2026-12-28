import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range502J1Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (432 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range502J1Table : List Erdos1011PriceWitness := [
  ⟨502, 432, 2, 8, 74⟩,
  ⟨502, 434, 2, 8, 78⟩,
  ⟨502, 436, 2, 8, 78⟩,
  ⟨502, 448, 2, 8, 66⟩,
  ⟨502, 450, 2, 8, 72⟩,
  ⟨502, 452, 2, 8, 72⟩,
  ⟨502, 464, 2, 8, 74⟩,
  ⟨502, 466, 2, 8, 78⟩,
  ⟨502, 468, 2, 8, 78⟩,
  ⟨502, 480, 0, 10, 62⟩,
  ⟨502, 482, 0, 10, 62⟩,
  ⟨502, 484, 0, 10, 62⟩,
  ⟨502, 496, 0, 10, 62⟩]

theorem erdos1011PriceS9A5L5Range502J1Keys : erdos1011PriceS9A5L5Range502J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range502J1Domain 502 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range502J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range502J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range502J1 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hJrange : 432 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L5Range502J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range502J1Keys erdos1011PriceS9A5L5Range502J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range502J1
