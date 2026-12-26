import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange762J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (682 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange762J1Table : List Erdos1011PriceWitness := [
  ⟨762, 682, 4, 10, 108⟩,
  ⟨762, 688, 4, 10, 104⟩,
  ⟨762, 690, 4, 10, 108⟩,
  ⟨762, 704, 4, 10, 94⟩,
  ⟨762, 706, 4, 10, 104⟩,
  ⟨762, 712, 4, 10, 104⟩,
  ⟨762, 714, 4, 10, 108⟩,
  ⟨762, 720, 4, 10, 104⟩,
  ⟨762, 722, 4, 10, 108⟩,
  ⟨762, 736, 2, 12, 96⟩,
  ⟨762, 738, 2, 12, 98⟩,
  ⟨762, 744, 2, 12, 96⟩,
  ⟨762, 746, 0, 12, 98⟩,
  ⟨762, 752, 2, 12, 96⟩,
  ⟨762, 754, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange762J1Keys : erdos1011PriceS10A7L5EdgeRange762J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange762J1Domain 762 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange762J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange762J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange762J1 {R J : Nat}
    (hR : 762 ≤ R ∧ R < 763) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 682 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange762J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange762J1Keys erdos1011PriceS10A7L5EdgeRange762J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange762J1
