import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1009J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (864 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1009J1Table : List Erdos1011PriceWitness := [
  ⟨1009, 864, 3, 10, 89⟩,
  ⟨1009, 865, 3, 11, 96⟩,
  ⟨1009, 880, 3, 11, 96⟩,
  ⟨1009, 896, 4, 8, 78⟩,
  ⟨1009, 897, 4, 8, 90⟩,
  ⟨1009, 912, 4, 8, 90⟩,
  ⟨1009, 928, 3, 10, 89⟩,
  ⟨1009, 929, 3, 11, 96⟩,
  ⟨1009, 944, 3, 11, 96⟩,
  ⟨1009, 960, 3, 10, 89⟩,
  ⟨1009, 961, 3, 11, 96⟩,
  ⟨1009, 976, 3, 11, 96⟩,
  ⟨1009, 992, 0, 12, 90⟩,
  ⟨1009, 993, 0, 12, 92⟩,
  ⟨1009, 1008, 0, 12, 92⟩]

theorem erdos1011PriceS10A7L5EdgeRange1009J1Keys : erdos1011PriceS10A7L5EdgeRange1009J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1009J1Domain 1009 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1009J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1009J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1009J1 {R J : Nat}
    (hR : 1009 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 864 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1009J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1009J1Keys erdos1011PriceS10A7L5EdgeRange1009J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1009J1
