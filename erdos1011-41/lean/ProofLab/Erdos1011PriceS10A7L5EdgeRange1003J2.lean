import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1003J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (842 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1003J2Table : List Erdos1011PriceWitness := [
  ⟨1003, 842, 3, 9, 106⟩,
  ⟨1003, 864, 2, 10, 92⟩,
  ⟨1003, 865, 2, 10, 100⟩,
  ⟨1003, 866, 2, 10, 100⟩,
  ⟨1003, 872, 2, 10, 100⟩,
  ⟨1003, 873, 2, 10, 108⟩,
  ⟨1003, 874, 2, 10, 108⟩,
  ⟨1003, 896, 3, 8, 87⟩,
  ⟨1003, 897, 3, 9, 99⟩,
  ⟨1003, 898, 3, 9, 99⟩,
  ⟨1003, 904, 3, 8, 98⟩,
  ⟨1003, 905, 3, 9, 106⟩,
  ⟨1003, 906, 3, 9, 106⟩,
  ⟨1003, 928, 2, 10, 92⟩,
  ⟨1003, 929, 2, 10, 100⟩,
  ⟨1003, 930, 2, 10, 100⟩,
  ⟨1003, 936, 2, 10, 100⟩,
  ⟨1003, 937, 2, 10, 108⟩,
  ⟨1003, 938, 2, 10, 108⟩,
  ⟨1003, 960, 2, 10, 92⟩,
  ⟨1003, 961, 2, 10, 100⟩,
  ⟨1003, 962, 2, 10, 100⟩,
  ⟨1003, 968, 2, 10, 100⟩,
  ⟨1003, 969, 2, 10, 108⟩,
  ⟨1003, 970, 2, 10, 108⟩,
  ⟨1003, 992, 0, 12, 92⟩,
  ⟨1003, 993, 0, 12, 94⟩,
  ⟨1003, 994, 0, 12, 94⟩,
  ⟨1003, 1000, 0, 12, 94⟩,
  ⟨1003, 1001, 0, 12, 100⟩,
  ⟨1003, 1002, 0, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange1003J2Keys : erdos1011PriceS10A7L5EdgeRange1003J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1003J2Domain 1003 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1003J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1003J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1003J2 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 842 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1003J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1003J2Keys erdos1011PriceS10A7L5EdgeRange1003J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1003J2
