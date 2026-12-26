import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range983J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range983J1Table : List Erdos1011PriceWitness := [
  ⟨983, 641, 4, 8, 92⟩,
  ⟨983, 642, 4, 8, 92⟩,
  ⟨983, 644, 4, 6, 90⟩,
  ⟨983, 645, 4, 8, 106⟩,
  ⟨983, 656, 4, 6, 90⟩,
  ⟨983, 658, 4, 8, 106⟩,
  ⟨983, 660, 4, 8, 106⟩,
  ⟨983, 704, 3, 8, 92⟩,
  ⟨983, 705, 3, 10, 102⟩,
  ⟨983, 706, 3, 10, 102⟩,
  ⟨983, 708, 3, 8, 104⟩,
  ⟨983, 709, 3, 10, 108⟩,
  ⟨983, 720, 3, 8, 104⟩,
  ⟨983, 722, 3, 10, 108⟩,
  ⟨983, 724, 3, 10, 114⟩,
  ⟨983, 768, 4, 6, 70⟩,
  ⟨983, 769, 4, 8, 92⟩,
  ⟨983, 770, 4, 8, 92⟩,
  ⟨983, 772, 4, 6, 90⟩,
  ⟨983, 773, 4, 8, 106⟩,
  ⟨983, 784, 4, 6, 90⟩,
  ⟨983, 786, 4, 8, 106⟩,
  ⟨983, 788, 4, 8, 106⟩,
  ⟨983, 832, 3, 8, 92⟩,
  ⟨983, 833, 3, 10, 102⟩,
  ⟨983, 834, 3, 10, 102⟩,
  ⟨983, 836, 3, 8, 104⟩,
  ⟨983, 837, 3, 10, 108⟩,
  ⟨983, 848, 3, 8, 104⟩,
  ⟨983, 850, 3, 10, 108⟩,
  ⟨983, 852, 3, 10, 114⟩,
  ⟨983, 896, 3, 8, 92⟩,
  ⟨983, 897, 3, 10, 102⟩,
  ⟨983, 898, 3, 10, 102⟩,
  ⟨983, 900, 3, 8, 104⟩,
  ⟨983, 901, 3, 10, 108⟩,
  ⟨983, 912, 3, 8, 104⟩,
  ⟨983, 914, 3, 10, 108⟩,
  ⟨983, 916, 3, 10, 114⟩,
  ⟨983, 960, 2, 10, 98⟩,
  ⟨983, 961, 2, 10, 96⟩,
  ⟨983, 962, 2, 10, 96⟩,
  ⟨983, 964, 0, 10, 98⟩,
  ⟨983, 976, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range983J1Keys : erdos1011PriceS10A5L5Range983J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range983J1Domain 983 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range983J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range983J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range983J1 {R J : Nat}
    (hR : 983 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range983J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range983J1Keys erdos1011PriceS10A5L5Range983J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range983J1
