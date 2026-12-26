import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1015J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1015J1Table : List Erdos1011PriceWitness := [
  ⟨1015, 641, 3, 6, 79⟩,
  ⟨1015, 642, 2, 6, 74⟩,
  ⟨1015, 644, 3, 5, 76⟩,
  ⟨1015, 645, 2, 8, 94⟩,
  ⟨1015, 656, 3, 5, 76⟩,
  ⟨1015, 657, 2, 6, 94⟩,
  ⟨1015, 658, 2, 6, 86⟩,
  ⟨1015, 660, 3, 6, 92⟩,
  ⟨1015, 661, 2, 8, 104⟩,
  ⟨1015, 672, 2, 6, 78⟩,
  ⟨1015, 673, 2, 8, 88⟩,
  ⟨1015, 674, 2, 8, 84⟩,
  ⟨1015, 676, 2, 8, 90⟩,
  ⟨1015, 677, 2, 8, 98⟩,
  ⟨1015, 768, 3, 5, 58⟩,
  ⟨1015, 770, 2, 6, 78⟩,
  ⟨1015, 772, 3, 5, 76⟩,
  ⟨1015, 784, 3, 5, 76⟩,
  ⟨1015, 786, 2, 8, 90⟩,
  ⟨1015, 788, 3, 6, 92⟩,
  ⟨1015, 800, 2, 6, 74⟩,
  ⟨1015, 802, 2, 8, 84⟩,
  ⟨1015, 804, 2, 6, 86⟩,
  ⟨1015, 832, 3, 6, 79⟩,
  ⟨1015, 834, 2, 8, 88⟩,
  ⟨1015, 836, 2, 6, 94⟩,
  ⟨1015, 848, 2, 8, 94⟩,
  ⟨1015, 850, 2, 8, 98⟩,
  ⟨1015, 852, 2, 8, 104⟩]

theorem erdos1011PriceS10A5L9Range1015J1Keys : erdos1011PriceS10A5L9Range1015J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1015J1Domain 1015 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1015J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1015J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1015J1 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1015J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1015J1Keys erdos1011PriceS10A5L9Range1015J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1015J1
