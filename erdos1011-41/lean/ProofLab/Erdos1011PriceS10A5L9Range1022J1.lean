import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1022J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1022J1Table : List Erdos1011PriceWitness := [
  ⟨1022, 656, 2, 6, 74⟩,
  ⟨1022, 658, 2, 6, 86⟩,
  ⟨1022, 660, 2, 8, 84⟩,
  ⟨1022, 672, 2, 6, 78⟩,
  ⟨1022, 674, 2, 8, 90⟩,
  ⟨1022, 676, 2, 8, 84⟩,
  ⟨1022, 680, 2, 8, 88⟩,
  ⟨1022, 682, 2, 8, 98⟩,
  ⟨1022, 768, 3, 3, 56⟩,
  ⟨1022, 770, 3, 5, 76⟩,
  ⟨1022, 772, 3, 5, 76⟩,
  ⟨1022, 776, 3, 5, 76⟩,
  ⟨1022, 778, 3, 6, 93⟩,
  ⟨1022, 784, 3, 5, 76⟩,
  ⟨1022, 786, 3, 6, 92⟩,
  ⟨1022, 788, 2, 8, 90⟩,
  ⟨1022, 800, 3, 5, 76⟩,
  ⟨1022, 802, 3, 6, 92⟩,
  ⟨1022, 804, 2, 6, 86⟩,
  ⟨1022, 808, 2, 6, 94⟩,
  ⟨1022, 810, 2, 8, 104⟩,
  ⟨1022, 832, 3, 5, 76⟩,
  ⟨1022, 834, 3, 6, 93⟩,
  ⟨1022, 836, 2, 6, 90⟩,
  ⟨1022, 840, 2, 6, 92⟩,
  ⟨1022, 842, 2, 8, 104⟩,
  ⟨1022, 848, 2, 8, 94⟩,
  ⟨1022, 850, 2, 8, 104⟩,
  ⟨1022, 852, 2, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range1022J1Keys : erdos1011PriceS10A5L9Range1022J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1022J1Domain 1022 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1022J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1022J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1022J1 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1022J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1022J1Keys erdos1011PriceS10A5L9Range1022J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1022J1
