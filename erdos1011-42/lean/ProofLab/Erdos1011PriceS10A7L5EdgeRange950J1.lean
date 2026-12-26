import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange950J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (816 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange950J1Table : List Erdos1011PriceWitness := [
  ⟨950, 816, 4, 10, 104⟩,
  ⟨950, 818, 4, 10, 108⟩,
  ⟨950, 820, 4, 10, 108⟩,
  ⟨950, 896, 4, 10, 94⟩,
  ⟨950, 898, 4, 10, 104⟩,
  ⟨950, 900, 4, 10, 104⟩,
  ⟨950, 912, 4, 10, 104⟩,
  ⟨950, 914, 4, 10, 108⟩,
  ⟨950, 916, 4, 10, 108⟩,
  ⟨950, 928, 2, 12, 96⟩,
  ⟨950, 930, 2, 12, 96⟩,
  ⟨950, 932, 2, 12, 96⟩,
  ⟨950, 944, 2, 12, 98⟩,
  ⟨950, 946, 0, 12, 98⟩,
  ⟨950, 948, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange950J1Keys : erdos1011PriceS10A7L5EdgeRange950J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange950J1Domain 950 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange950J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange950J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange950J1 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 951) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 816 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange950J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange950J1Keys erdos1011PriceS10A7L5EdgeRange950J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange950J1
