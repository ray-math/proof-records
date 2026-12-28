import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range999J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (514 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range999J1Table : List Erdos1011PriceWitness := [
  ⟨999, 514, 3, 5, 58⟩,
  ⟨999, 516, 3, 5, 58⟩,
  ⟨999, 517, 3, 5, 73⟩,
  ⟨999, 544, 3, 5, 58⟩,
  ⟨999, 545, 3, 7, 76⟩,
  ⟨999, 546, 3, 7, 76⟩,
  ⟨999, 548, 3, 7, 76⟩,
  ⟨999, 549, 3, 7, 87⟩,
  ⟨999, 576, 3, 5, 58⟩,
  ⟨999, 577, 3, 7, 76⟩,
  ⟨999, 578, 3, 7, 76⟩,
  ⟨999, 580, 3, 7, 76⟩,
  ⟨999, 581, 3, 7, 87⟩,
  ⟨999, 608, 3, 7, 76⟩,
  ⟨999, 609, 3, 8, 89⟩,
  ⟨999, 610, 3, 8, 90⟩,
  ⟨999, 612, 3, 8, 89⟩,
  ⟨999, 613, 3, 8, 97⟩,
  ⟨999, 640, 3, 5, 58⟩,
  ⟨999, 641, 3, 7, 76⟩,
  ⟨999, 642, 3, 7, 76⟩,
  ⟨999, 644, 3, 7, 76⟩,
  ⟨999, 645, 3, 7, 87⟩,
  ⟨999, 672, 3, 7, 76⟩,
  ⟨999, 673, 3, 8, 89⟩,
  ⟨999, 674, 3, 8, 90⟩,
  ⟨999, 676, 3, 8, 89⟩,
  ⟨999, 677, 3, 8, 97⟩,
  ⟨999, 704, 3, 7, 76⟩,
  ⟨999, 705, 3, 8, 89⟩,
  ⟨999, 706, 3, 8, 90⟩,
  ⟨999, 708, 3, 8, 89⟩,
  ⟨999, 709, 3, 8, 97⟩,
  ⟨999, 736, 2, 8, 88⟩,
  ⟨999, 737, 2, 10, 96⟩,
  ⟨999, 738, 2, 10, 92⟩,
  ⟨999, 740, 2, 10, 96⟩,
  ⟨999, 768, 3, 5, 58⟩,
  ⟨999, 769, 3, 7, 76⟩,
  ⟨999, 770, 3, 7, 76⟩,
  ⟨999, 772, 3, 7, 76⟩,
  ⟨999, 773, 3, 7, 87⟩,
  ⟨999, 800, 3, 7, 76⟩,
  ⟨999, 801, 3, 8, 89⟩,
  ⟨999, 802, 3, 8, 90⟩,
  ⟨999, 804, 3, 8, 89⟩,
  ⟨999, 805, 3, 8, 97⟩,
  ⟨999, 832, 3, 7, 76⟩,
  ⟨999, 833, 3, 8, 89⟩,
  ⟨999, 834, 3, 8, 90⟩,
  ⟨999, 836, 3, 8, 89⟩,
  ⟨999, 837, 3, 8, 97⟩,
  ⟨999, 864, 2, 8, 88⟩,
  ⟨999, 865, 2, 10, 96⟩,
  ⟨999, 866, 2, 10, 92⟩,
  ⟨999, 868, 2, 10, 96⟩,
  ⟨999, 896, 3, 7, 76⟩,
  ⟨999, 897, 3, 8, 89⟩,
  ⟨999, 898, 3, 8, 90⟩,
  ⟨999, 900, 3, 8, 89⟩,
  ⟨999, 901, 3, 8, 97⟩,
  ⟨999, 928, 2, 8, 88⟩,
  ⟨999, 929, 2, 10, 96⟩,
  ⟨999, 930, 2, 10, 92⟩,
  ⟨999, 932, 2, 10, 96⟩,
  ⟨999, 960, 2, 8, 88⟩,
  ⟨999, 961, 2, 10, 96⟩,
  ⟨999, 962, 2, 10, 92⟩,
  ⟨999, 964, 2, 10, 96⟩,
  ⟨999, 992, 0, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range999J1Keys : erdos1011PriceS10A5L5Range999J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range999J1Domain 999 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range999J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range999J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range999J1 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 514 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range999J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range999J1Keys erdos1011PriceS10A5L5Range999J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range999J1
