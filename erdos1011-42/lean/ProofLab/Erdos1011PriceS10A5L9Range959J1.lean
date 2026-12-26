import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range959J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (648 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range959J1Table : List Erdos1011PriceWitness := [
  ⟨959, 648, 3, 5, 76⟩,
  ⟨959, 649, 2, 6, 92⟩,
  ⟨959, 650, 2, 6, 94⟩,
  ⟨959, 656, 3, 5, 76⟩,
  ⟨959, 657, 2, 6, 90⟩,
  ⟨959, 658, 2, 6, 86⟩,
  ⟨959, 660, 2, 8, 90⟩,
  ⟨959, 661, 2, 8, 98⟩,
  ⟨959, 672, 3, 5, 76⟩,
  ⟨959, 673, 3, 6, 93⟩,
  ⟨959, 674, 3, 6, 92⟩,
  ⟨959, 676, 3, 6, 92⟩,
  ⟨959, 677, 2, 8, 104⟩,
  ⟨959, 680, 3, 6, 93⟩,
  ⟨959, 681, 2, 8, 104⟩,
  ⟨959, 682, 2, 8, 104⟩,
  ⟨959, 768, 3, 5, 58⟩,
  ⟨959, 770, 2, 6, 78⟩,
  ⟨959, 772, 2, 6, 74⟩,
  ⟨959, 776, 2, 6, 76⟩,
  ⟨959, 778, 2, 8, 88⟩,
  ⟨959, 784, 2, 6, 74⟩,
  ⟨959, 786, 2, 8, 84⟩,
  ⟨959, 788, 2, 8, 84⟩,
  ⟨959, 800, 3, 5, 76⟩,
  ⟨959, 802, 2, 8, 90⟩,
  ⟨959, 804, 2, 6, 86⟩,
  ⟨959, 808, 2, 6, 90⟩,
  ⟨959, 810, 2, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range959J1Keys : erdos1011PriceS10A5L9Range959J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range959J1Domain 959 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range959J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range959J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range959J1 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 648 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range959J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range959J1Keys erdos1011PriceS10A5L9Range959J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range959J1
