import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange987J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange987J1Table : List Erdos1011PriceWitness := [
  ⟨987, 656, 3, 7, 83⟩,
  ⟨987, 657, 3, 8, 94⟩,
  ⟨987, 658, 3, 7, 94⟩,
  ⟨987, 704, 3, 7, 83⟩,
  ⟨987, 706, 3, 7, 94⟩,
  ⟨987, 712, 3, 7, 94⟩,
  ⟨987, 714, 3, 8, 104⟩,
  ⟨987, 720, 3, 8, 97⟩,
  ⟨987, 722, 3, 8, 104⟩,
  ⟨987, 768, 4, 6, 66⟩,
  ⟨987, 769, 3, 8, 81⟩,
  ⟨987, 770, 3, 7, 83⟩,
  ⟨987, 776, 3, 7, 83⟩,
  ⟨987, 777, 3, 8, 94⟩,
  ⟨987, 778, 3, 8, 97⟩,
  ⟨987, 784, 3, 7, 83⟩,
  ⟨987, 785, 3, 8, 94⟩,
  ⟨987, 786, 3, 7, 94⟩,
  ⟨987, 832, 3, 7, 83⟩,
  ⟨987, 834, 3, 7, 94⟩,
  ⟨987, 840, 3, 7, 94⟩,
  ⟨987, 842, 3, 8, 104⟩,
  ⟨987, 848, 3, 8, 97⟩,
  ⟨987, 850, 3, 8, 104⟩,
  ⟨987, 896, 3, 8, 81⟩,
  ⟨987, 897, 2, 10, 86⟩,
  ⟨987, 898, 2, 8, 92⟩,
  ⟨987, 904, 2, 10, 90⟩,
  ⟨987, 905, 2, 10, 92⟩,
  ⟨987, 906, 2, 10, 98⟩,
  ⟨987, 912, 2, 10, 90⟩,
  ⟨987, 913, 2, 10, 92⟩,
  ⟨987, 914, 2, 10, 94⟩,
  ⟨987, 960, 2, 8, 92⟩,
  ⟨987, 962, 2, 10, 96⟩,
  ⟨987, 968, 2, 10, 94⟩,
  ⟨987, 970, 2, 10, 100⟩,
  ⟨987, 976, 2, 10, 98⟩,
  ⟨987, 978, 2, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange987J1Keys : erdos1011PriceS10A6L7EdgeRange987J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange987J1Domain 987 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange987J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange987J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange987J1 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange987J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange987J1Keys erdos1011PriceS10A6L7EdgeRange987J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange987J1
