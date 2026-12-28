import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1019J3Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (961 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1019J3Table : List Erdos1011PriceWitness := [
  ⟨1019, 961, 2, 10, 100⟩,
  ⟨1019, 962, 2, 10, 100⟩,
  ⟨1019, 968, 2, 10, 100⟩,
  ⟨1019, 969, 2, 10, 110⟩,
  ⟨1019, 970, 2, 10, 110⟩,
  ⟨1019, 976, 2, 10, 100⟩,
  ⟨1019, 978, 2, 10, 110⟩,
  ⟨1019, 992, 0, 12, 98⟩,
  ⟨1019, 993, 0, 12, 100⟩,
  ⟨1019, 994, 0, 12, 100⟩,
  ⟨1019, 1000, 0, 12, 100⟩,
  ⟨1019, 1001, 0, 12, 106⟩,
  ⟨1019, 1002, 0, 12, 106⟩,
  ⟨1019, 1008, 0, 12, 100⟩,
  ⟨1019, 1010, 0, 12, 106⟩]

theorem erdos1011PriceS10A7L5EdgeRange1019J3Keys : erdos1011PriceS10A7L5EdgeRange1019J3Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1019J3Domain 1019 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1019J3Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1019J3Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1019J3 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 961 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1019J3Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1019J3Keys erdos1011PriceS10A7L5EdgeRange1019J3Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1019J3
