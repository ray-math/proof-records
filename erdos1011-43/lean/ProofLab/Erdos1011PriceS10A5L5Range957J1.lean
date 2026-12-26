import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range957J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range957J1Table : List Erdos1011PriceWitness := [
  ⟨957, 641, 4, 6, 90⟩,
  ⟨957, 644, 4, 6, 90⟩,
  ⟨957, 645, 4, 8, 106⟩,
  ⟨957, 648, 4, 8, 92⟩,
  ⟨957, 649, 4, 8, 106⟩,
  ⟨957, 656, 4, 8, 92⟩,
  ⟨957, 660, 4, 8, 106⟩,
  ⟨957, 672, 3, 8, 92⟩,
  ⟨957, 673, 3, 8, 104⟩,
  ⟨957, 676, 3, 8, 104⟩,
  ⟨957, 677, 3, 10, 114⟩,
  ⟨957, 680, 3, 10, 102⟩,
  ⟨957, 681, 3, 10, 108⟩,
  ⟨957, 688, 3, 10, 102⟩,
  ⟨957, 692, 3, 10, 108⟩,
  ⟨957, 768, 4, 6, 70⟩,
  ⟨957, 769, 4, 6, 90⟩,
  ⟨957, 772, 4, 6, 90⟩,
  ⟨957, 773, 4, 8, 106⟩,
  ⟨957, 776, 4, 8, 92⟩,
  ⟨957, 777, 4, 8, 106⟩,
  ⟨957, 784, 4, 8, 92⟩,
  ⟨957, 788, 4, 8, 106⟩,
  ⟨957, 800, 3, 8, 92⟩,
  ⟨957, 801, 3, 8, 104⟩,
  ⟨957, 804, 3, 8, 104⟩,
  ⟨957, 805, 3, 10, 114⟩,
  ⟨957, 808, 3, 10, 102⟩,
  ⟨957, 809, 3, 10, 108⟩,
  ⟨957, 816, 3, 10, 102⟩,
  ⟨957, 820, 3, 10, 108⟩,
  ⟨957, 896, 3, 8, 92⟩,
  ⟨957, 897, 3, 8, 104⟩,
  ⟨957, 900, 3, 8, 104⟩,
  ⟨957, 901, 3, 10, 114⟩,
  ⟨957, 904, 3, 10, 102⟩,
  ⟨957, 905, 3, 10, 108⟩,
  ⟨957, 912, 3, 10, 102⟩,
  ⟨957, 916, 3, 10, 108⟩,
  ⟨957, 928, 2, 10, 98⟩,
  ⟨957, 929, 0, 10, 98⟩,
  ⟨957, 932, 0, 10, 98⟩,
  ⟨957, 936, 2, 10, 96⟩,
  ⟨957, 944, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L5Range957J1Keys : erdos1011PriceS10A5L5Range957J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range957J1Domain 957 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range957J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range957J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range957J1 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range957J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range957J1Keys erdos1011PriceS10A5L5Range957J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range957J1
