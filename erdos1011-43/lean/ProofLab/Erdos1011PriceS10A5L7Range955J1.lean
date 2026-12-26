import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range955J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range955J1Table : List Erdos1011PriceWitness := [
  ⟨955, 656, 3, 8, 80⟩,
  ⟨955, 657, 2, 8, 92⟩,
  ⟨955, 658, 2, 8, 92⟩,
  ⟨955, 672, 3, 7, 83⟩,
  ⟨955, 673, 3, 8, 96⟩,
  ⟨955, 674, 3, 7, 94⟩,
  ⟨955, 680, 3, 7, 94⟩,
  ⟨955, 681, 3, 8, 102⟩,
  ⟨955, 682, 3, 8, 102⟩,
  ⟨955, 768, 4, 6, 66⟩,
  ⟨955, 769, 3, 7, 83⟩,
  ⟨955, 770, 3, 7, 83⟩,
  ⟨955, 776, 3, 7, 83⟩,
  ⟨955, 777, 3, 7, 94⟩,
  ⟨955, 778, 3, 8, 96⟩,
  ⟨955, 784, 3, 8, 80⟩,
  ⟨955, 785, 2, 8, 92⟩,
  ⟨955, 786, 2, 8, 92⟩,
  ⟨955, 800, 3, 7, 83⟩,
  ⟨955, 801, 3, 8, 96⟩,
  ⟨955, 802, 3, 7, 94⟩,
  ⟨955, 808, 3, 7, 94⟩,
  ⟨955, 809, 3, 8, 102⟩,
  ⟨955, 810, 3, 8, 102⟩,
  ⟨955, 896, 2, 8, 80⟩,
  ⟨955, 897, 2, 8, 86⟩,
  ⟨955, 898, 2, 8, 86⟩,
  ⟨955, 904, 2, 8, 88⟩,
  ⟨955, 905, 0, 10, 92⟩,
  ⟨955, 906, 2, 10, 96⟩,
  ⟨955, 912, 2, 10, 84⟩,
  ⟨955, 913, 2, 10, 88⟩,
  ⟨955, 914, 2, 10, 88⟩,
  ⟨955, 928, 2, 8, 88⟩,
  ⟨955, 929, 2, 10, 96⟩,
  ⟨955, 930, 0, 10, 92⟩,
  ⟨955, 936, 2, 8, 94⟩]

theorem erdos1011PriceS10A5L7Range955J1Keys : erdos1011PriceS10A5L7Range955J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range955J1Domain 955 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range955J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range955J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range955J1 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range955J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range955J1Keys erdos1011PriceS10A5L7Range955J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range955J1
