import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange989J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange989J1Table : List Erdos1011PriceWitness := [
  ⟨989, 656, 3, 7, 83⟩,
  ⟨989, 657, 3, 7, 94⟩,
  ⟨989, 660, 3, 7, 94⟩,
  ⟨989, 661, 3, 8, 104⟩,
  ⟨989, 704, 3, 7, 83⟩,
  ⟨989, 708, 3, 7, 94⟩,
  ⟨989, 712, 3, 8, 94⟩,
  ⟨989, 720, 3, 8, 97⟩,
  ⟨989, 724, 3, 8, 104⟩,
  ⟨989, 768, 4, 6, 66⟩,
  ⟨989, 769, 3, 7, 83⟩,
  ⟨989, 772, 3, 7, 83⟩,
  ⟨989, 773, 3, 8, 97⟩,
  ⟨989, 776, 3, 8, 81⟩,
  ⟨989, 777, 3, 8, 94⟩,
  ⟨989, 784, 3, 7, 83⟩,
  ⟨989, 785, 3, 7, 94⟩,
  ⟨989, 788, 3, 7, 94⟩,
  ⟨989, 789, 3, 8, 104⟩,
  ⟨989, 832, 3, 7, 83⟩,
  ⟨989, 836, 3, 7, 94⟩,
  ⟨989, 840, 3, 8, 94⟩,
  ⟨989, 848, 3, 8, 97⟩,
  ⟨989, 852, 3, 8, 104⟩,
  ⟨989, 896, 3, 8, 81⟩,
  ⟨989, 897, 2, 10, 90⟩,
  ⟨989, 900, 2, 8, 92⟩,
  ⟨989, 901, 2, 10, 98⟩,
  ⟨989, 904, 2, 10, 86⟩,
  ⟨989, 905, 2, 10, 92⟩,
  ⟨989, 912, 2, 8, 92⟩,
  ⟨989, 913, 2, 10, 94⟩,
  ⟨989, 916, 2, 10, 96⟩,
  ⟨989, 917, 2, 10, 100⟩,
  ⟨989, 960, 2, 10, 90⟩,
  ⟨989, 964, 2, 10, 94⟩,
  ⟨989, 968, 2, 10, 92⟩,
  ⟨989, 976, 2, 10, 98⟩,
  ⟨989, 980, 2, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange989J1Keys : erdos1011PriceS10A6L7EdgeRange989J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange989J1Domain 989 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange989J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange989J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange989J1 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange989J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange989J1Keys erdos1011PriceS10A6L7EdgeRange989J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange989J1
