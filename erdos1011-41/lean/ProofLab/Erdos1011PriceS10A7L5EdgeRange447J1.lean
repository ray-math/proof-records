import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange447J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (421 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange447J1Table : List Erdos1011PriceWitness := [
  ⟨447, 421, 3, 12, 126⟩,
  ⟨447, 424, 4, 10, 114⟩,
  ⟨447, 425, 3, 12, 126⟩,
  ⟨447, 426, 3, 12, 126⟩,
  ⟨447, 432, 4, 10, 114⟩,
  ⟨447, 434, 3, 12, 126⟩,
  ⟨447, 436, 3, 12, 126⟩]

theorem erdos1011PriceS10A7L5EdgeRange447J1Keys : erdos1011PriceS10A7L5EdgeRange447J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange447J1Domain 447 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange447J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange447J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange447J1 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 421 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange447J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange447J1Keys erdos1011PriceS10A7L5EdgeRange447J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange447J1
