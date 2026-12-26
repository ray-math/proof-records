import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1007J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (642 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1007J1Table : List Erdos1011PriceWitness := [
  ⟨1007, 642, 2, 6, 78⟩,
  ⟨1007, 644, 2, 6, 76⟩,
  ⟨1007, 645, 2, 8, 88⟩,
  ⟨1007, 648, 3, 5, 76⟩,
  ⟨1007, 649, 2, 6, 94⟩,
  ⟨1007, 650, 2, 6, 92⟩,
  ⟨1007, 672, 3, 5, 76⟩,
  ⟨1007, 673, 2, 8, 94⟩,
  ⟨1007, 674, 2, 6, 92⟩,
  ⟨1007, 676, 2, 6, 90⟩,
  ⟨1007, 677, 2, 8, 98⟩,
  ⟨1007, 680, 3, 6, 93⟩,
  ⟨1007, 681, 2, 8, 104⟩,
  ⟨1007, 682, 2, 8, 104⟩,
  ⟨1007, 768, 3, 5, 58⟩,
  ⟨1007, 770, 3, 6, 79⟩,
  ⟨1007, 772, 2, 6, 74⟩,
  ⟨1007, 776, 3, 5, 76⟩,
  ⟨1007, 778, 2, 8, 94⟩,
  ⟨1007, 800, 3, 5, 76⟩,
  ⟨1007, 802, 2, 6, 94⟩,
  ⟨1007, 804, 2, 6, 86⟩,
  ⟨1007, 808, 3, 6, 92⟩,
  ⟨1007, 810, 2, 8, 104⟩,
  ⟨1007, 832, 2, 6, 78⟩,
  ⟨1007, 834, 2, 8, 88⟩,
  ⟨1007, 836, 2, 8, 84⟩,
  ⟨1007, 840, 2, 8, 90⟩,
  ⟨1007, 842, 2, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range1007J1Keys : erdos1011PriceS10A5L9Range1007J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1007J1Domain 1007 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1007J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1007J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1007J1 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 642 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1007J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1007J1Keys erdos1011PriceS10A5L9Range1007J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1007J1
