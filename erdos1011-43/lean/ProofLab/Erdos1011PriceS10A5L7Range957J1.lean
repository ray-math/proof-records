import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range957J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range957J1Table : List Erdos1011PriceWitness := [
  ⟨957, 641, 4, 6, 86⟩,
  ⟨957, 644, 3, 7, 88⟩,
  ⟨957, 645, 3, 7, 99⟩,
  ⟨957, 648, 3, 8, 85⟩,
  ⟨957, 649, 3, 8, 96⟩,
  ⟨957, 656, 3, 8, 85⟩,
  ⟨957, 657, 3, 8, 96⟩,
  ⟨957, 660, 3, 8, 97⟩,
  ⟨957, 661, 3, 8, 104⟩,
  ⟨957, 672, 3, 7, 88⟩,
  ⟨957, 673, 3, 7, 99⟩,
  ⟨957, 676, 3, 7, 99⟩,
  ⟨957, 677, 3, 8, 106⟩,
  ⟨957, 680, 3, 8, 97⟩,
  ⟨957, 681, 3, 8, 104⟩,
  ⟨957, 768, 4, 6, 68⟩,
  ⟨957, 769, 4, 6, 86⟩,
  ⟨957, 772, 3, 7, 88⟩,
  ⟨957, 773, 3, 7, 99⟩,
  ⟨957, 776, 3, 8, 85⟩,
  ⟨957, 777, 3, 8, 96⟩,
  ⟨957, 784, 3, 8, 85⟩,
  ⟨957, 785, 3, 8, 96⟩,
  ⟨957, 788, 3, 8, 97⟩,
  ⟨957, 789, 3, 8, 104⟩,
  ⟨957, 800, 3, 7, 88⟩,
  ⟨957, 801, 3, 7, 99⟩,
  ⟨957, 804, 3, 7, 99⟩,
  ⟨957, 805, 3, 8, 106⟩,
  ⟨957, 808, 3, 8, 97⟩,
  ⟨957, 809, 3, 8, 104⟩,
  ⟨957, 896, 2, 8, 80⟩,
  ⟨957, 897, 2, 8, 90⟩,
  ⟨957, 900, 2, 8, 88⟩,
  ⟨957, 901, 2, 8, 96⟩,
  ⟨957, 904, 2, 10, 86⟩,
  ⟨957, 905, 0, 10, 92⟩,
  ⟨957, 912, 2, 10, 86⟩,
  ⟨957, 913, 0, 10, 92⟩,
  ⟨957, 916, 2, 10, 92⟩,
  ⟨957, 928, 2, 8, 88⟩,
  ⟨957, 929, 2, 8, 96⟩,
  ⟨957, 932, 0, 10, 92⟩,
  ⟨957, 936, 2, 10, 92⟩]

theorem erdos1011PriceS10A5L7Range957J1Keys : erdos1011PriceS10A5L7Range957J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range957J1Domain 957 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range957J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range957J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range957J1 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range957J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range957J1Keys erdos1011PriceS10A5L7Range957J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range957J1
