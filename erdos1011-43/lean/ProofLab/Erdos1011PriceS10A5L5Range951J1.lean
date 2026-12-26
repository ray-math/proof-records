import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range951J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range951J1Table : List Erdos1011PriceWitness := [
  ⟨951, 641, 4, 8, 92⟩,
  ⟨951, 642, 4, 8, 92⟩,
  ⟨951, 644, 4, 6, 90⟩,
  ⟨951, 645, 4, 8, 106⟩,
  ⟨951, 656, 4, 6, 90⟩,
  ⟨951, 658, 4, 8, 106⟩,
  ⟨951, 660, 4, 8, 106⟩,
  ⟨951, 672, 3, 8, 92⟩,
  ⟨951, 673, 3, 10, 102⟩,
  ⟨951, 674, 3, 10, 102⟩,
  ⟨951, 676, 3, 8, 104⟩,
  ⟨951, 677, 3, 10, 108⟩,
  ⟨951, 688, 3, 8, 104⟩,
  ⟨951, 690, 3, 10, 108⟩,
  ⟨951, 692, 3, 10, 114⟩,
  ⟨951, 768, 4, 6, 70⟩,
  ⟨951, 769, 4, 8, 92⟩,
  ⟨951, 770, 4, 8, 92⟩,
  ⟨951, 772, 4, 6, 90⟩,
  ⟨951, 773, 4, 8, 106⟩,
  ⟨951, 784, 4, 6, 90⟩,
  ⟨951, 786, 4, 8, 106⟩,
  ⟨951, 788, 4, 8, 106⟩,
  ⟨951, 800, 3, 8, 92⟩,
  ⟨951, 801, 3, 10, 102⟩,
  ⟨951, 802, 3, 10, 102⟩,
  ⟨951, 804, 3, 8, 104⟩,
  ⟨951, 805, 3, 10, 108⟩,
  ⟨951, 816, 3, 8, 104⟩,
  ⟨951, 818, 3, 10, 108⟩,
  ⟨951, 820, 3, 10, 114⟩,
  ⟨951, 896, 3, 8, 92⟩,
  ⟨951, 897, 3, 10, 102⟩,
  ⟨951, 898, 3, 10, 102⟩,
  ⟨951, 900, 3, 8, 104⟩,
  ⟨951, 901, 3, 10, 108⟩,
  ⟨951, 912, 3, 8, 104⟩,
  ⟨951, 914, 3, 10, 108⟩,
  ⟨951, 916, 3, 10, 114⟩,
  ⟨951, 928, 2, 10, 98⟩,
  ⟨951, 929, 2, 10, 96⟩,
  ⟨951, 930, 2, 10, 96⟩,
  ⟨951, 932, 0, 10, 98⟩,
  ⟨951, 944, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range951J1Keys : erdos1011PriceS10A5L5Range951J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range951J1Domain 951 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range951J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range951J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range951J1 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range951J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range951J1Keys erdos1011PriceS10A5L5Range951J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range951J1
