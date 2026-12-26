import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range990J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (642 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range990J1Table : List Erdos1011PriceWitness := [
  ⟨990, 642, 3, 7, 88⟩,
  ⟨990, 644, 3, 8, 85⟩,
  ⟨990, 648, 3, 8, 85⟩,
  ⟨990, 650, 3, 8, 97⟩,
  ⟨990, 656, 3, 7, 88⟩,
  ⟨990, 658, 3, 7, 99⟩,
  ⟨990, 660, 3, 8, 97⟩,
  ⟨990, 704, 4, 6, 86⟩,
  ⟨990, 706, 3, 7, 99⟩,
  ⟨990, 708, 3, 8, 96⟩,
  ⟨990, 712, 3, 8, 96⟩,
  ⟨990, 714, 3, 8, 104⟩,
  ⟨990, 720, 3, 7, 99⟩,
  ⟨990, 722, 3, 8, 106⟩,
  ⟨990, 724, 3, 8, 104⟩,
  ⟨990, 768, 4, 6, 68⟩,
  ⟨990, 770, 3, 7, 88⟩,
  ⟨990, 772, 3, 8, 85⟩,
  ⟨990, 776, 3, 8, 85⟩,
  ⟨990, 778, 3, 8, 97⟩,
  ⟨990, 784, 3, 7, 88⟩,
  ⟨990, 786, 3, 7, 99⟩,
  ⟨990, 788, 3, 8, 97⟩,
  ⟨990, 832, 4, 6, 86⟩,
  ⟨990, 834, 3, 7, 99⟩,
  ⟨990, 836, 3, 8, 96⟩,
  ⟨990, 840, 3, 8, 96⟩,
  ⟨990, 842, 3, 8, 104⟩,
  ⟨990, 848, 3, 7, 99⟩,
  ⟨990, 850, 3, 8, 106⟩,
  ⟨990, 852, 3, 8, 104⟩,
  ⟨990, 896, 2, 8, 80⟩,
  ⟨990, 898, 2, 8, 88⟩,
  ⟨990, 900, 2, 10, 86⟩,
  ⟨990, 904, 2, 10, 86⟩,
  ⟨990, 906, 2, 10, 92⟩,
  ⟨990, 912, 2, 8, 88⟩,
  ⟨990, 914, 0, 10, 92⟩,
  ⟨990, 916, 2, 10, 92⟩,
  ⟨990, 960, 2, 8, 90⟩,
  ⟨990, 962, 2, 8, 96⟩,
  ⟨990, 964, 0, 10, 92⟩,
  ⟨990, 968, 0, 10, 92⟩,
  ⟨990, 976, 2, 8, 96⟩]

theorem erdos1011PriceS10A5L7Range990J1Keys : erdos1011PriceS10A5L7Range990J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range990J1Domain 990 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range990J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range990J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range990J1 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 642 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range990J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range990J1Keys erdos1011PriceS10A5L7Range990J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range990J1
