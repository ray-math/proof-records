import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1018J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (850 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1018J2Table : List Erdos1011PriceWitness := [
  ⟨1018, 850, 3, 9, 106⟩,
  ⟨1018, 864, 2, 10, 92⟩,
  ⟨1018, 866, 2, 10, 100⟩,
  ⟨1018, 872, 2, 10, 100⟩,
  ⟨1018, 874, 2, 10, 108⟩,
  ⟨1018, 880, 2, 10, 100⟩,
  ⟨1018, 882, 2, 10, 108⟩,
  ⟨1018, 896, 3, 8, 87⟩,
  ⟨1018, 898, 3, 8, 98⟩,
  ⟨1018, 904, 3, 9, 99⟩,
  ⟨1018, 906, 3, 9, 106⟩,
  ⟨1018, 912, 3, 9, 99⟩,
  ⟨1018, 914, 3, 9, 106⟩,
  ⟨1018, 928, 2, 10, 92⟩,
  ⟨1018, 930, 2, 10, 100⟩,
  ⟨1018, 936, 2, 10, 100⟩,
  ⟨1018, 938, 2, 10, 108⟩,
  ⟨1018, 944, 2, 10, 100⟩,
  ⟨1018, 946, 2, 10, 108⟩,
  ⟨1018, 960, 2, 10, 92⟩,
  ⟨1018, 962, 2, 10, 100⟩,
  ⟨1018, 968, 2, 10, 100⟩,
  ⟨1018, 970, 2, 10, 108⟩,
  ⟨1018, 976, 2, 10, 100⟩,
  ⟨1018, 978, 2, 10, 108⟩,
  ⟨1018, 992, 0, 12, 92⟩,
  ⟨1018, 994, 0, 12, 94⟩,
  ⟨1018, 1000, 0, 12, 94⟩,
  ⟨1018, 1002, 0, 12, 100⟩,
  ⟨1018, 1008, 0, 12, 94⟩,
  ⟨1018, 1010, 0, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange1018J2Keys : erdos1011PriceS10A7L5EdgeRange1018J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1018J2Domain 1018 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1018J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1018J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1018J2 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 850 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1018J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1018J2Keys erdos1011PriceS10A7L5EdgeRange1018J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1018J2
