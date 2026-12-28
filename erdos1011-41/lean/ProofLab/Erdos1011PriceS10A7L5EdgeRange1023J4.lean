import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1023J4Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (930 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1023J4Table : List Erdos1011PriceWitness := [
  ⟨1023, 930, 2, 10, 100⟩,
  ⟨1023, 932, 2, 10, 100⟩,
  ⟨1023, 933, 2, 10, 112⟩,
  ⟨1023, 936, 2, 10, 100⟩,
  ⟨1023, 937, 2, 10, 112⟩,
  ⟨1023, 938, 2, 10, 112⟩,
  ⟨1023, 944, 2, 10, 100⟩,
  ⟨1023, 946, 2, 10, 112⟩,
  ⟨1023, 948, 2, 10, 112⟩,
  ⟨1023, 960, 2, 8, 80⟩,
  ⟨1023, 961, 2, 10, 100⟩,
  ⟨1023, 962, 2, 10, 100⟩,
  ⟨1023, 964, 2, 10, 100⟩,
  ⟨1023, 965, 2, 10, 112⟩,
  ⟨1023, 968, 2, 10, 100⟩,
  ⟨1023, 969, 2, 10, 112⟩,
  ⟨1023, 970, 2, 10, 112⟩,
  ⟨1023, 976, 2, 10, 100⟩,
  ⟨1023, 978, 2, 10, 112⟩,
  ⟨1023, 980, 2, 10, 112⟩,
  ⟨1023, 992, 0, 12, 100⟩,
  ⟨1023, 993, 0, 12, 102⟩,
  ⟨1023, 994, 0, 12, 102⟩,
  ⟨1023, 996, 0, 12, 102⟩,
  ⟨1023, 997, 0, 12, 108⟩,
  ⟨1023, 1000, 0, 12, 102⟩,
  ⟨1023, 1001, 0, 12, 108⟩,
  ⟨1023, 1002, 0, 12, 108⟩,
  ⟨1023, 1008, 0, 12, 102⟩,
  ⟨1023, 1010, 0, 12, 108⟩,
  ⟨1023, 1012, 0, 12, 108⟩]

theorem erdos1011PriceS10A7L5EdgeRange1023J4Keys : erdos1011PriceS10A7L5EdgeRange1023J4Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1023J4Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1023J4Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1023J4Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1023J4 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 930 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1023J4Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1023J4Keys erdos1011PriceS10A7L5EdgeRange1023J4Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1023J4
