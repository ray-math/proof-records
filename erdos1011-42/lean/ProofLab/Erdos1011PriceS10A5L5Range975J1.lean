import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range975J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range975J1Table : List Erdos1011PriceWitness := [
  ⟨975, 641, 4, 6, 90⟩,
  ⟨975, 642, 4, 8, 92⟩,
  ⟨975, 644, 4, 8, 92⟩,
  ⟨975, 645, 4, 8, 106⟩,
  ⟨975, 648, 4, 6, 90⟩,
  ⟨975, 649, 4, 8, 106⟩,
  ⟨975, 650, 4, 8, 106⟩,
  ⟨975, 704, 3, 8, 92⟩,
  ⟨975, 705, 3, 8, 104⟩,
  ⟨975, 706, 3, 10, 102⟩,
  ⟨975, 708, 3, 10, 102⟩,
  ⟨975, 709, 3, 10, 108⟩,
  ⟨975, 712, 3, 8, 104⟩,
  ⟨975, 713, 3, 10, 114⟩,
  ⟨975, 714, 3, 10, 108⟩,
  ⟨975, 768, 4, 6, 70⟩,
  ⟨975, 769, 4, 6, 90⟩,
  ⟨975, 770, 4, 8, 92⟩,
  ⟨975, 772, 4, 8, 92⟩,
  ⟨975, 773, 4, 8, 106⟩,
  ⟨975, 776, 4, 6, 90⟩,
  ⟨975, 777, 4, 8, 106⟩,
  ⟨975, 778, 4, 8, 106⟩,
  ⟨975, 832, 3, 8, 92⟩,
  ⟨975, 833, 3, 8, 104⟩,
  ⟨975, 834, 3, 10, 102⟩,
  ⟨975, 836, 3, 10, 102⟩,
  ⟨975, 837, 3, 10, 108⟩,
  ⟨975, 840, 3, 8, 104⟩,
  ⟨975, 841, 3, 10, 114⟩,
  ⟨975, 842, 3, 10, 108⟩,
  ⟨975, 896, 3, 8, 92⟩,
  ⟨975, 897, 3, 8, 104⟩,
  ⟨975, 898, 3, 10, 102⟩,
  ⟨975, 900, 3, 10, 102⟩,
  ⟨975, 901, 3, 10, 108⟩,
  ⟨975, 904, 3, 8, 104⟩,
  ⟨975, 905, 3, 10, 114⟩,
  ⟨975, 906, 3, 10, 108⟩,
  ⟨975, 960, 2, 10, 98⟩,
  ⟨975, 961, 0, 10, 98⟩,
  ⟨975, 962, 2, 10, 96⟩,
  ⟨975, 964, 2, 10, 96⟩,
  ⟨975, 968, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range975J1Keys : erdos1011PriceS10A5L5Range975J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range975J1Domain 975 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range975J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range975J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range975J1 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 976) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range975J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range975J1Keys erdos1011PriceS10A5L5Range975J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range975J1
