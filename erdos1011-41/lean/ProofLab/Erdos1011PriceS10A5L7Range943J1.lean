import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range943J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range943J1Table : List Erdos1011PriceWitness := [
  ⟨943, 641, 3, 7, 88⟩,
  ⟨943, 642, 3, 8, 85⟩,
  ⟨943, 644, 3, 8, 85⟩,
  ⟨943, 645, 3, 8, 97⟩,
  ⟨943, 648, 3, 7, 88⟩,
  ⟨943, 649, 3, 7, 99⟩,
  ⟨943, 650, 3, 8, 97⟩,
  ⟨943, 672, 4, 6, 86⟩,
  ⟨943, 673, 3, 7, 99⟩,
  ⟨943, 674, 3, 8, 96⟩,
  ⟨943, 676, 3, 8, 96⟩,
  ⟨943, 677, 3, 8, 104⟩,
  ⟨943, 680, 3, 7, 99⟩,
  ⟨943, 681, 3, 8, 106⟩,
  ⟨943, 682, 3, 8, 104⟩,
  ⟨943, 768, 4, 6, 68⟩,
  ⟨943, 769, 3, 7, 88⟩,
  ⟨943, 770, 3, 8, 85⟩,
  ⟨943, 772, 3, 8, 85⟩,
  ⟨943, 773, 3, 8, 97⟩,
  ⟨943, 776, 3, 7, 88⟩,
  ⟨943, 777, 3, 7, 99⟩,
  ⟨943, 778, 3, 8, 97⟩,
  ⟨943, 800, 4, 6, 86⟩,
  ⟨943, 801, 3, 7, 99⟩,
  ⟨943, 802, 3, 8, 96⟩,
  ⟨943, 804, 3, 8, 96⟩,
  ⟨943, 805, 3, 8, 104⟩,
  ⟨943, 808, 3, 7, 99⟩,
  ⟨943, 809, 3, 8, 106⟩,
  ⟨943, 810, 3, 8, 104⟩,
  ⟨943, 896, 2, 8, 80⟩,
  ⟨943, 897, 2, 8, 88⟩,
  ⟨943, 898, 2, 10, 86⟩,
  ⟨943, 900, 2, 10, 86⟩,
  ⟨943, 901, 2, 10, 92⟩,
  ⟨943, 904, 2, 8, 88⟩,
  ⟨943, 905, 0, 10, 92⟩,
  ⟨943, 906, 2, 10, 92⟩,
  ⟨943, 928, 2, 8, 90⟩,
  ⟨943, 929, 2, 8, 96⟩,
  ⟨943, 930, 0, 10, 92⟩,
  ⟨943, 932, 0, 10, 92⟩,
  ⟨943, 936, 2, 8, 96⟩]

theorem erdos1011PriceS10A5L7Range943J1Keys : erdos1011PriceS10A5L7Range943J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range943J1Domain 943 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range943J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range943J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range943J1 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range943J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range943J1Keys erdos1011PriceS10A5L7Range943J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range943J1
