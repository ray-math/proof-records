import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1015J3Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (961 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1015J3Table : List Erdos1011PriceWitness := [
  ⟨1015, 961, 2, 10, 100⟩,
  ⟨1015, 962, 2, 10, 100⟩,
  ⟨1015, 964, 2, 10, 100⟩,
  ⟨1015, 965, 2, 10, 110⟩,
  ⟨1015, 976, 2, 10, 100⟩,
  ⟨1015, 978, 2, 10, 110⟩,
  ⟨1015, 980, 2, 10, 110⟩,
  ⟨1015, 992, 0, 12, 98⟩,
  ⟨1015, 993, 0, 12, 100⟩,
  ⟨1015, 994, 0, 12, 100⟩,
  ⟨1015, 996, 0, 12, 100⟩,
  ⟨1015, 997, 0, 12, 106⟩,
  ⟨1015, 1008, 0, 12, 100⟩,
  ⟨1015, 1010, 0, 12, 106⟩,
  ⟨1015, 1012, 0, 12, 106⟩]

theorem erdos1011PriceS10A7L5EdgeRange1015J3Keys : erdos1011PriceS10A7L5EdgeRange1015J3Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1015J3Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1015J3Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1015J3Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1015J3 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 961 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1015J3Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1015J3Keys erdos1011PriceS10A7L5EdgeRange1015J3Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1015J3
