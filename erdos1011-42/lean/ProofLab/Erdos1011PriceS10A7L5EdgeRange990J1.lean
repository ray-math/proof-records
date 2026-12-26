import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange990J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (642 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange990J1Table : List Erdos1011PriceWitness := [
  ⟨990, 642, 4, 6, 90⟩,
  ⟨990, 644, 4, 8, 92⟩,
  ⟨990, 648, 4, 8, 92⟩,
  ⟨990, 650, 4, 8, 106⟩,
  ⟨990, 656, 4, 6, 90⟩,
  ⟨990, 658, 4, 8, 106⟩,
  ⟨990, 660, 4, 8, 106⟩,
  ⟨990, 704, 4, 8, 92⟩,
  ⟨990, 706, 3, 9, 106⟩,
  ⟨990, 708, 3, 10, 105⟩,
  ⟨990, 712, 3, 10, 105⟩,
  ⟨990, 714, 3, 10, 114⟩,
  ⟨990, 720, 3, 9, 106⟩,
  ⟨990, 722, 3, 10, 117⟩,
  ⟨990, 724, 3, 10, 114⟩,
  ⟨990, 768, 4, 6, 70⟩,
  ⟨990, 770, 4, 6, 90⟩,
  ⟨990, 772, 4, 8, 92⟩,
  ⟨990, 776, 4, 8, 92⟩,
  ⟨990, 778, 4, 8, 106⟩,
  ⟨990, 784, 4, 6, 90⟩,
  ⟨990, 786, 4, 8, 106⟩,
  ⟨990, 788, 4, 8, 106⟩,
  ⟨990, 832, 4, 8, 92⟩,
  ⟨990, 834, 3, 9, 106⟩,
  ⟨990, 836, 3, 10, 105⟩,
  ⟨990, 840, 3, 10, 105⟩,
  ⟨990, 842, 3, 10, 114⟩,
  ⟨990, 848, 3, 9, 106⟩,
  ⟨990, 850, 3, 10, 117⟩,
  ⟨990, 852, 3, 10, 114⟩,
  ⟨990, 896, 4, 8, 92⟩,
  ⟨990, 898, 3, 9, 106⟩,
  ⟨990, 900, 3, 10, 105⟩,
  ⟨990, 904, 3, 10, 105⟩,
  ⟨990, 906, 3, 10, 114⟩,
  ⟨990, 912, 3, 9, 106⟩,
  ⟨990, 914, 3, 10, 117⟩,
  ⟨990, 916, 3, 10, 114⟩,
  ⟨990, 960, 2, 10, 104⟩,
  ⟨990, 962, 2, 12, 110⟩,
  ⟨990, 964, 2, 12, 108⟩,
  ⟨990, 968, 2, 12, 108⟩,
  ⟨990, 970, 1, 12, 112⟩,
  ⟨990, 976, 2, 12, 110⟩,
  ⟨990, 978, 0, 12, 114⟩,
  ⟨990, 980, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange990J1Keys : erdos1011PriceS10A7L5EdgeRange990J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange990J1Domain 990 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange990J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange990J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange990J1 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 642 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange990J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange990J1Keys erdos1011PriceS10A7L5EdgeRange990J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange990J1
