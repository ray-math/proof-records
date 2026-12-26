import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1019J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (642 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1019J1Table : List Erdos1011PriceWitness := [
  ⟨1019, 642, 3, 5, 76⟩,
  ⟨1019, 648, 3, 5, 76⟩,
  ⟨1019, 649, 2, 8, 90⟩,
  ⟨1019, 650, 3, 6, 92⟩,
  ⟨1019, 656, 2, 6, 74⟩,
  ⟨1019, 657, 2, 8, 84⟩,
  ⟨1019, 658, 2, 6, 86⟩,
  ⟨1019, 672, 3, 6, 79⟩,
  ⟨1019, 673, 2, 8, 88⟩,
  ⟨1019, 674, 2, 6, 94⟩,
  ⟨1019, 680, 2, 8, 94⟩,
  ⟨1019, 681, 2, 8, 98⟩,
  ⟨1019, 682, 2, 8, 104⟩,
  ⟨1019, 768, 3, 5, 58⟩,
  ⟨1019, 770, 3, 5, 76⟩,
  ⟨1019, 776, 3, 5, 76⟩,
  ⟨1019, 778, 3, 6, 93⟩,
  ⟨1019, 784, 2, 6, 76⟩,
  ⟨1019, 786, 2, 6, 90⟩,
  ⟨1019, 800, 2, 6, 78⟩,
  ⟨1019, 802, 2, 6, 92⟩,
  ⟨1019, 808, 2, 6, 92⟩,
  ⟨1019, 810, 2, 8, 104⟩,
  ⟨1019, 832, 3, 6, 79⟩,
  ⟨1019, 834, 2, 8, 94⟩,
  ⟨1019, 840, 2, 6, 94⟩,
  ⟨1019, 842, 2, 8, 104⟩,
  ⟨1019, 848, 2, 8, 88⟩,
  ⟨1019, 850, 2, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range1019J1Keys : erdos1011PriceS10A5L9Range1019J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1019J1Domain 1019 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1019J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1019J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1019J1 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 642 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1019J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1019J1Keys erdos1011PriceS10A5L9Range1019J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1019J1
