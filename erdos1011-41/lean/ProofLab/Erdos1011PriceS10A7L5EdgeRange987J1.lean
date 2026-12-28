import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange987J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange987J1Table : List Erdos1011PriceWitness := [
  ⟨987, 641, 4, 8, 92⟩,
  ⟨987, 642, 4, 6, 90⟩,
  ⟨987, 648, 4, 6, 90⟩,
  ⟨987, 649, 4, 8, 106⟩,
  ⟨987, 650, 4, 8, 106⟩,
  ⟨987, 656, 4, 8, 92⟩,
  ⟨987, 658, 4, 8, 106⟩,
  ⟨987, 704, 4, 8, 92⟩,
  ⟨987, 705, 3, 10, 105⟩,
  ⟨987, 706, 3, 9, 106⟩,
  ⟨987, 712, 3, 9, 106⟩,
  ⟨987, 713, 3, 10, 114⟩,
  ⟨987, 714, 3, 10, 117⟩,
  ⟨987, 720, 3, 10, 105⟩,
  ⟨987, 722, 3, 10, 114⟩,
  ⟨987, 768, 4, 6, 70⟩,
  ⟨987, 769, 4, 8, 92⟩,
  ⟨987, 770, 4, 6, 90⟩,
  ⟨987, 776, 4, 6, 90⟩,
  ⟨987, 777, 4, 8, 106⟩,
  ⟨987, 778, 4, 8, 106⟩,
  ⟨987, 784, 4, 8, 92⟩,
  ⟨987, 786, 4, 8, 106⟩,
  ⟨987, 832, 4, 8, 92⟩,
  ⟨987, 833, 3, 10, 105⟩,
  ⟨987, 834, 3, 9, 106⟩,
  ⟨987, 840, 3, 9, 106⟩,
  ⟨987, 841, 3, 10, 114⟩,
  ⟨987, 842, 3, 10, 117⟩,
  ⟨987, 848, 3, 10, 105⟩,
  ⟨987, 850, 3, 10, 114⟩,
  ⟨987, 896, 4, 8, 92⟩,
  ⟨987, 897, 3, 10, 105⟩,
  ⟨987, 898, 3, 9, 106⟩,
  ⟨987, 904, 3, 9, 106⟩,
  ⟨987, 905, 3, 10, 114⟩,
  ⟨987, 906, 3, 10, 117⟩,
  ⟨987, 912, 3, 10, 105⟩,
  ⟨987, 914, 3, 10, 114⟩,
  ⟨987, 960, 2, 10, 104⟩,
  ⟨987, 961, 2, 12, 108⟩,
  ⟨987, 962, 2, 12, 110⟩,
  ⟨987, 968, 2, 12, 110⟩,
  ⟨987, 969, 1, 12, 112⟩,
  ⟨987, 970, 0, 12, 114⟩,
  ⟨987, 976, 2, 12, 108⟩,
  ⟨987, 978, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange987J1Keys : erdos1011PriceS10A7L5EdgeRange987J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange987J1Domain 987 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange987J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange987J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange987J1 {R J : Nat}
    (hR : 987 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange987J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange987J1Keys erdos1011PriceS10A7L5EdgeRange987J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange987J1
