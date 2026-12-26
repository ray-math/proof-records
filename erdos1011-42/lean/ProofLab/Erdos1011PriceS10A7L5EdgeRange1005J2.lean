import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1005J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (841 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1005J2Table : List Erdos1011PriceWitness := [
  ⟨1005, 841, 3, 9, 106⟩,
  ⟨1005, 864, 2, 10, 92⟩,
  ⟨1005, 865, 2, 10, 100⟩,
  ⟨1005, 868, 2, 10, 100⟩,
  ⟨1005, 869, 2, 10, 108⟩,
  ⟨1005, 872, 2, 10, 100⟩,
  ⟨1005, 873, 2, 10, 108⟩,
  ⟨1005, 896, 3, 8, 87⟩,
  ⟨1005, 897, 3, 8, 98⟩,
  ⟨1005, 900, 3, 9, 99⟩,
  ⟨1005, 901, 3, 9, 106⟩,
  ⟨1005, 904, 3, 9, 99⟩,
  ⟨1005, 905, 3, 9, 106⟩,
  ⟨1005, 928, 2, 10, 92⟩,
  ⟨1005, 929, 2, 10, 100⟩,
  ⟨1005, 932, 2, 10, 100⟩,
  ⟨1005, 933, 2, 10, 108⟩,
  ⟨1005, 936, 2, 10, 100⟩,
  ⟨1005, 937, 2, 10, 108⟩,
  ⟨1005, 960, 2, 10, 92⟩,
  ⟨1005, 961, 2, 10, 100⟩,
  ⟨1005, 964, 2, 10, 100⟩,
  ⟨1005, 965, 2, 10, 108⟩,
  ⟨1005, 968, 2, 10, 100⟩,
  ⟨1005, 969, 2, 10, 108⟩,
  ⟨1005, 992, 0, 12, 92⟩,
  ⟨1005, 993, 0, 12, 94⟩,
  ⟨1005, 996, 0, 12, 94⟩,
  ⟨1005, 997, 0, 12, 100⟩,
  ⟨1005, 1000, 0, 12, 94⟩,
  ⟨1005, 1001, 0, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange1005J2Keys : erdos1011PriceS10A7L5EdgeRange1005J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1005J2Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1005J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1005J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1005J2 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 841 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1005J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1005J2Keys erdos1011PriceS10A7L5EdgeRange1005J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1005J2
