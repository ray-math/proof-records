import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range987J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range987J1Table : List Erdos1011PriceWitness := [
  ⟨987, 656, 3, 7, 83⟩,
  ⟨987, 657, 2, 8, 92⟩,
  ⟨987, 658, 3, 7, 94⟩,
  ⟨987, 704, 3, 7, 83⟩,
  ⟨987, 706, 3, 7, 94⟩,
  ⟨987, 712, 3, 7, 94⟩,
  ⟨987, 714, 3, 8, 102⟩,
  ⟨987, 720, 3, 8, 96⟩,
  ⟨987, 722, 3, 8, 102⟩,
  ⟨987, 768, 4, 6, 66⟩,
  ⟨987, 769, 3, 8, 80⟩,
  ⟨987, 770, 3, 7, 83⟩,
  ⟨987, 776, 3, 7, 83⟩,
  ⟨987, 777, 2, 8, 92⟩,
  ⟨987, 778, 3, 8, 96⟩,
  ⟨987, 784, 3, 7, 83⟩,
  ⟨987, 785, 2, 8, 92⟩,
  ⟨987, 786, 3, 7, 94⟩,
  ⟨987, 832, 3, 7, 83⟩,
  ⟨987, 834, 3, 7, 94⟩,
  ⟨987, 840, 3, 7, 94⟩,
  ⟨987, 842, 3, 8, 102⟩,
  ⟨987, 848, 3, 8, 96⟩,
  ⟨987, 850, 3, 8, 102⟩,
  ⟨987, 896, 2, 8, 80⟩,
  ⟨987, 897, 2, 10, 84⟩,
  ⟨987, 898, 2, 8, 88⟩,
  ⟨987, 904, 2, 8, 86⟩,
  ⟨987, 905, 2, 10, 88⟩,
  ⟨987, 906, 2, 10, 96⟩,
  ⟨987, 912, 2, 8, 86⟩,
  ⟨987, 913, 2, 10, 88⟩,
  ⟨987, 914, 0, 10, 92⟩,
  ⟨987, 960, 2, 8, 88⟩,
  ⟨987, 962, 2, 8, 94⟩,
  ⟨987, 968, 0, 10, 92⟩,
  ⟨987, 976, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L7Range987J1Keys : erdos1011PriceS10A5L7Range987J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range987J1Domain 987 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range987J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range987J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range987J1 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range987J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range987J1Keys erdos1011PriceS10A5L7Range987J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range987J1
