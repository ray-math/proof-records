import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange989J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange989J1Table : List Erdos1011PriceWitness := [
  ⟨989, 641, 4, 6, 90⟩,
  ⟨989, 644, 4, 6, 90⟩,
  ⟨989, 645, 4, 8, 106⟩,
  ⟨989, 648, 4, 8, 92⟩,
  ⟨989, 649, 4, 8, 106⟩,
  ⟨989, 656, 4, 8, 92⟩,
  ⟨989, 660, 4, 8, 106⟩,
  ⟨989, 704, 4, 8, 92⟩,
  ⟨989, 705, 3, 9, 106⟩,
  ⟨989, 708, 3, 9, 106⟩,
  ⟨989, 709, 3, 10, 117⟩,
  ⟨989, 712, 3, 10, 105⟩,
  ⟨989, 713, 3, 10, 114⟩,
  ⟨989, 720, 3, 10, 105⟩,
  ⟨989, 724, 3, 10, 114⟩,
  ⟨989, 768, 4, 6, 70⟩,
  ⟨989, 769, 4, 6, 90⟩,
  ⟨989, 772, 4, 6, 90⟩,
  ⟨989, 773, 4, 8, 106⟩,
  ⟨989, 776, 4, 8, 92⟩,
  ⟨989, 777, 4, 8, 106⟩,
  ⟨989, 784, 4, 8, 92⟩,
  ⟨989, 788, 4, 8, 106⟩,
  ⟨989, 832, 4, 8, 92⟩,
  ⟨989, 833, 3, 9, 106⟩,
  ⟨989, 836, 3, 9, 106⟩,
  ⟨989, 837, 3, 10, 117⟩,
  ⟨989, 840, 3, 10, 105⟩,
  ⟨989, 841, 3, 10, 114⟩,
  ⟨989, 848, 3, 10, 105⟩,
  ⟨989, 852, 3, 10, 114⟩,
  ⟨989, 896, 4, 8, 92⟩,
  ⟨989, 897, 3, 9, 106⟩,
  ⟨989, 900, 3, 9, 106⟩,
  ⟨989, 901, 3, 10, 117⟩,
  ⟨989, 904, 3, 10, 105⟩,
  ⟨989, 905, 3, 10, 114⟩,
  ⟨989, 912, 3, 10, 105⟩,
  ⟨989, 916, 3, 10, 114⟩,
  ⟨989, 960, 2, 10, 104⟩,
  ⟨989, 961, 2, 12, 110⟩,
  ⟨989, 964, 2, 12, 110⟩,
  ⟨989, 965, 0, 12, 114⟩,
  ⟨989, 968, 2, 12, 108⟩,
  ⟨989, 969, 1, 12, 112⟩,
  ⟨989, 976, 2, 12, 108⟩,
  ⟨989, 980, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange989J1Keys : erdos1011PriceS10A7L5EdgeRange989J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange989J1Domain 989 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange989J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange989J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange989J1 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange989J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange989J1Keys erdos1011PriceS10A7L5EdgeRange989J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange989J1
