import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range943J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range943J1Table : List Erdos1011PriceWitness := [
  ⟨943, 641, 4, 6, 90⟩,
  ⟨943, 642, 4, 8, 92⟩,
  ⟨943, 644, 4, 8, 92⟩,
  ⟨943, 645, 4, 8, 106⟩,
  ⟨943, 648, 4, 6, 90⟩,
  ⟨943, 649, 4, 8, 106⟩,
  ⟨943, 650, 4, 8, 106⟩,
  ⟨943, 672, 3, 8, 92⟩,
  ⟨943, 673, 3, 8, 104⟩,
  ⟨943, 674, 3, 10, 102⟩,
  ⟨943, 676, 3, 10, 102⟩,
  ⟨943, 677, 3, 10, 108⟩,
  ⟨943, 680, 3, 8, 104⟩,
  ⟨943, 681, 3, 10, 114⟩,
  ⟨943, 682, 3, 10, 108⟩,
  ⟨943, 768, 4, 6, 70⟩,
  ⟨943, 769, 4, 6, 90⟩,
  ⟨943, 770, 4, 8, 92⟩,
  ⟨943, 772, 4, 8, 92⟩,
  ⟨943, 773, 4, 8, 106⟩,
  ⟨943, 776, 4, 6, 90⟩,
  ⟨943, 777, 4, 8, 106⟩,
  ⟨943, 778, 4, 8, 106⟩,
  ⟨943, 800, 3, 8, 92⟩,
  ⟨943, 801, 3, 8, 104⟩,
  ⟨943, 802, 3, 10, 102⟩,
  ⟨943, 804, 3, 10, 102⟩,
  ⟨943, 805, 3, 10, 108⟩,
  ⟨943, 808, 3, 8, 104⟩,
  ⟨943, 809, 3, 10, 114⟩,
  ⟨943, 810, 3, 10, 108⟩,
  ⟨943, 896, 3, 8, 92⟩,
  ⟨943, 897, 3, 8, 104⟩,
  ⟨943, 898, 3, 10, 102⟩,
  ⟨943, 900, 3, 10, 102⟩,
  ⟨943, 901, 3, 10, 108⟩,
  ⟨943, 904, 3, 8, 104⟩,
  ⟨943, 905, 3, 10, 114⟩,
  ⟨943, 906, 3, 10, 108⟩,
  ⟨943, 928, 2, 10, 98⟩,
  ⟨943, 929, 0, 10, 98⟩,
  ⟨943, 930, 2, 10, 96⟩,
  ⟨943, 932, 2, 10, 96⟩,
  ⟨943, 936, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range943J1Keys : erdos1011PriceS10A5L5Range943J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range943J1Domain 943 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range943J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range943J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range943J1 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range943J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range943J1Keys erdos1011PriceS10A5L5Range943J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range943J1
