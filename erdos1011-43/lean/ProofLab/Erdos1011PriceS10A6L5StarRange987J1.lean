import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange987J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange987J1Table : List Erdos1011PriceWitness := [
  ⟨987, 641, 4, 8, 92⟩,
  ⟨987, 642, 4, 6, 90⟩,
  ⟨987, 648, 4, 6, 90⟩,
  ⟨987, 649, 4, 8, 106⟩,
  ⟨987, 650, 4, 8, 106⟩,
  ⟨987, 656, 4, 8, 92⟩,
  ⟨987, 658, 4, 8, 106⟩,
  ⟨987, 704, 4, 8, 92⟩,
  ⟨987, 705, 3, 10, 104⟩,
  ⟨987, 706, 3, 9, 106⟩,
  ⟨987, 712, 3, 9, 106⟩,
  ⟨987, 713, 3, 10, 112⟩,
  ⟨987, 714, 3, 10, 116⟩,
  ⟨987, 720, 3, 10, 104⟩,
  ⟨987, 722, 3, 10, 112⟩,
  ⟨987, 768, 4, 6, 70⟩,
  ⟨987, 769, 4, 8, 92⟩,
  ⟨987, 770, 4, 6, 90⟩,
  ⟨987, 776, 4, 6, 90⟩,
  ⟨987, 777, 4, 8, 106⟩,
  ⟨987, 778, 4, 8, 106⟩,
  ⟨987, 784, 4, 8, 92⟩,
  ⟨987, 786, 4, 8, 106⟩,
  ⟨987, 832, 4, 8, 92⟩,
  ⟨987, 833, 3, 10, 104⟩,
  ⟨987, 834, 3, 9, 106⟩,
  ⟨987, 840, 3, 9, 106⟩,
  ⟨987, 841, 3, 10, 112⟩,
  ⟨987, 842, 3, 10, 116⟩,
  ⟨987, 848, 3, 10, 104⟩,
  ⟨987, 850, 3, 10, 112⟩,
  ⟨987, 896, 4, 8, 92⟩,
  ⟨987, 897, 3, 10, 104⟩,
  ⟨987, 898, 3, 9, 106⟩,
  ⟨987, 904, 3, 9, 106⟩,
  ⟨987, 905, 3, 10, 112⟩,
  ⟨987, 906, 3, 10, 116⟩,
  ⟨987, 912, 3, 10, 104⟩,
  ⟨987, 914, 3, 10, 112⟩,
  ⟨987, 960, 2, 10, 100⟩,
  ⟨987, 961, 2, 12, 106⟩,
  ⟨987, 962, 2, 10, 104⟩,
  ⟨987, 968, 2, 10, 104⟩,
  ⟨987, 969, 0, 12, 104⟩,
  ⟨987, 970, 0, 12, 104⟩,
  ⟨987, 976, 2, 12, 106⟩,
  ⟨987, 978, 0, 12, 104⟩]

theorem erdos1011PriceS10A6L5StarRange987J1Keys : erdos1011PriceS10A6L5StarRange987J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange987J1Domain 987 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange987J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange987J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange987J1 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange987J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange987J1Keys erdos1011PriceS10A6L5StarRange987J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange987J1
