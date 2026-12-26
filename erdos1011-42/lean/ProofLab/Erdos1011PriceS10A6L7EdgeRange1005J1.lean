import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1005J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (672 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1005J1Table : List Erdos1011PriceWitness := [
  ⟨1005, 672, 3, 7, 83⟩,
  ⟨1005, 673, 3, 7, 94⟩,
  ⟨1005, 676, 3, 7, 94⟩,
  ⟨1005, 677, 3, 8, 104⟩,
  ⟨1005, 680, 3, 8, 97⟩,
  ⟨1005, 681, 3, 8, 104⟩,
  ⟨1005, 704, 3, 8, 81⟩,
  ⟨1005, 708, 3, 8, 94⟩,
  ⟨1005, 712, 3, 8, 94⟩,
  ⟨1005, 768, 4, 6, 66⟩,
  ⟨1005, 769, 3, 7, 83⟩,
  ⟨1005, 772, 3, 7, 83⟩,
  ⟨1005, 773, 3, 8, 97⟩,
  ⟨1005, 776, 3, 7, 83⟩,
  ⟨1005, 777, 3, 7, 94⟩,
  ⟨1005, 800, 3, 7, 83⟩,
  ⟨1005, 801, 3, 7, 94⟩,
  ⟨1005, 804, 3, 7, 94⟩,
  ⟨1005, 805, 3, 8, 104⟩,
  ⟨1005, 808, 3, 8, 97⟩,
  ⟨1005, 809, 3, 8, 104⟩,
  ⟨1005, 832, 3, 8, 81⟩,
  ⟨1005, 836, 3, 8, 94⟩,
  ⟨1005, 840, 3, 8, 94⟩,
  ⟨1005, 896, 3, 8, 81⟩,
  ⟨1005, 897, 2, 8, 92⟩,
  ⟨1005, 900, 2, 10, 90⟩,
  ⟨1005, 901, 2, 10, 98⟩,
  ⟨1005, 904, 2, 10, 90⟩,
  ⟨1005, 905, 2, 10, 94⟩,
  ⟨1005, 928, 2, 8, 92⟩,
  ⟨1005, 929, 2, 10, 96⟩,
  ⟨1005, 932, 2, 10, 94⟩,
  ⟨1005, 933, 2, 10, 100⟩,
  ⟨1005, 936, 2, 10, 98⟩,
  ⟨1005, 937, 2, 10, 100⟩,
  ⟨1005, 960, 2, 10, 86⟩,
  ⟨1005, 964, 2, 10, 92⟩,
  ⟨1005, 968, 2, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange1005J1Keys : erdos1011PriceS10A6L7EdgeRange1005J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1005J1Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1005J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1005J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1005J1 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 672 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1005J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1005J1Keys erdos1011PriceS10A6L7EdgeRange1005J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1005J1
