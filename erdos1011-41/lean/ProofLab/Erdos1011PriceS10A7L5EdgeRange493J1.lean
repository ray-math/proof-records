import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange493J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (421 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange493J1Table : List Erdos1011PriceWitness := [
  ⟨493, 421, 4, 10, 108⟩,
  ⟨493, 424, 4, 10, 104⟩,
  ⟨493, 425, 4, 10, 108⟩,
  ⟨493, 448, 4, 10, 94⟩,
  ⟨493, 449, 4, 10, 104⟩,
  ⟨493, 452, 4, 10, 104⟩,
  ⟨493, 453, 4, 10, 108⟩,
  ⟨493, 456, 4, 10, 104⟩,
  ⟨493, 457, 4, 10, 108⟩,
  ⟨493, 480, 2, 12, 96⟩,
  ⟨493, 481, 2, 12, 98⟩,
  ⟨493, 484, 2, 12, 96⟩,
  ⟨493, 485, 0, 12, 98⟩,
  ⟨493, 488, 2, 12, 96⟩,
  ⟨493, 489, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange493J1Keys : erdos1011PriceS10A7L5EdgeRange493J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange493J1Domain 493 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange493J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange493J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange493J1 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 421 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange493J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange493J1Keys erdos1011PriceS10A7L5EdgeRange493J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange493J1
