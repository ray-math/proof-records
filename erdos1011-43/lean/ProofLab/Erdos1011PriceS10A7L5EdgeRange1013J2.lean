import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1013J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (852 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1013J2Table : List Erdos1011PriceWitness := [
  ⟨1013, 852, 3, 9, 106⟩,
  ⟨1013, 864, 2, 10, 92⟩,
  ⟨1013, 865, 2, 10, 100⟩,
  ⟨1013, 868, 2, 10, 100⟩,
  ⟨1013, 869, 2, 10, 108⟩,
  ⟨1013, 880, 2, 10, 100⟩,
  ⟨1013, 884, 2, 10, 108⟩,
  ⟨1013, 896, 3, 8, 87⟩,
  ⟨1013, 897, 3, 9, 99⟩,
  ⟨1013, 900, 3, 8, 98⟩,
  ⟨1013, 901, 3, 9, 106⟩,
  ⟨1013, 912, 3, 9, 99⟩,
  ⟨1013, 916, 3, 9, 106⟩,
  ⟨1013, 928, 2, 10, 92⟩,
  ⟨1013, 929, 2, 10, 100⟩,
  ⟨1013, 932, 2, 10, 100⟩,
  ⟨1013, 933, 2, 10, 108⟩,
  ⟨1013, 944, 2, 10, 100⟩,
  ⟨1013, 948, 2, 10, 108⟩,
  ⟨1013, 960, 2, 10, 92⟩,
  ⟨1013, 961, 2, 10, 100⟩,
  ⟨1013, 964, 2, 10, 100⟩,
  ⟨1013, 965, 2, 10, 108⟩,
  ⟨1013, 976, 2, 10, 100⟩,
  ⟨1013, 980, 2, 10, 108⟩,
  ⟨1013, 992, 0, 12, 92⟩,
  ⟨1013, 993, 0, 12, 94⟩,
  ⟨1013, 996, 0, 12, 94⟩,
  ⟨1013, 997, 0, 12, 100⟩,
  ⟨1013, 1008, 0, 12, 94⟩,
  ⟨1013, 1012, 0, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange1013J2Keys : erdos1011PriceS10A7L5EdgeRange1013J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1013J2Domain 1013 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1013J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1013J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1013J2 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 852 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1013J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1013J2Keys erdos1011PriceS10A7L5EdgeRange1013J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1013J2
