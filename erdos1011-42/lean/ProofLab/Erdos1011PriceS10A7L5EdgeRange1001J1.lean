import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1001J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1001J1Table : List Erdos1011PriceWitness := [
  ⟨1001, 641, 4, 6, 84⟩,
  ⟨1001, 648, 4, 6, 84⟩,
  ⟨1001, 649, 4, 8, 92⟩,
  ⟨1001, 672, 4, 8, 84⟩,
  ⟨1001, 673, 4, 8, 94⟩,
  ⟨1001, 680, 4, 8, 94⟩,
  ⟨1001, 681, 4, 8, 98⟩,
  ⟨1001, 704, 4, 8, 84⟩,
  ⟨1001, 705, 4, 8, 94⟩,
  ⟨1001, 712, 4, 8, 94⟩,
  ⟨1001, 713, 4, 8, 98⟩,
  ⟨1001, 736, 3, 10, 93⟩,
  ⟨1001, 737, 2, 12, 98⟩,
  ⟨1001, 744, 2, 12, 98⟩,
  ⟨1001, 745, 2, 12, 98⟩,
  ⟨1001, 768, 4, 6, 68⟩,
  ⟨1001, 769, 4, 6, 84⟩,
  ⟨1001, 776, 4, 6, 84⟩,
  ⟨1001, 777, 4, 8, 92⟩,
  ⟨1001, 800, 4, 8, 84⟩,
  ⟨1001, 801, 4, 8, 94⟩,
  ⟨1001, 808, 4, 8, 94⟩,
  ⟨1001, 809, 4, 8, 98⟩,
  ⟨1001, 832, 4, 8, 84⟩,
  ⟨1001, 833, 4, 8, 94⟩,
  ⟨1001, 840, 4, 8, 94⟩,
  ⟨1001, 841, 4, 8, 98⟩,
  ⟨1001, 864, 3, 10, 93⟩,
  ⟨1001, 865, 2, 12, 98⟩,
  ⟨1001, 872, 2, 12, 98⟩,
  ⟨1001, 873, 2, 12, 98⟩,
  ⟨1001, 896, 4, 8, 84⟩,
  ⟨1001, 897, 4, 8, 94⟩,
  ⟨1001, 904, 4, 8, 94⟩,
  ⟨1001, 905, 4, 8, 98⟩,
  ⟨1001, 928, 3, 10, 93⟩,
  ⟨1001, 929, 2, 12, 98⟩,
  ⟨1001, 936, 2, 12, 98⟩,
  ⟨1001, 937, 2, 12, 98⟩,
  ⟨1001, 960, 3, 10, 93⟩,
  ⟨1001, 961, 2, 12, 98⟩,
  ⟨1001, 968, 2, 12, 98⟩,
  ⟨1001, 969, 2, 12, 98⟩,
  ⟨1001, 992, 0, 12, 86⟩,
  ⟨1001, 993, 0, 12, 88⟩,
  ⟨1001, 1000, 0, 12, 88⟩,
  ⟨1001, 1001, 0, 12, 94⟩]

theorem erdos1011PriceS10A7L5EdgeRange1001J1Keys : erdos1011PriceS10A7L5EdgeRange1001J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1001J1Domain 1001 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1001J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1001J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1001J1 {R J : Nat}
    (hR : 1001 ≤ R ∧ R < 1002) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1001J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1001J1Keys erdos1011PriceS10A7L5EdgeRange1001J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1001J1
