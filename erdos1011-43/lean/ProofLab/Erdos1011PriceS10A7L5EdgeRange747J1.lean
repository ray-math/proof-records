import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange747J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (680 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange747J1Table : List Erdos1011PriceWitness := [
  ⟨747, 680, 4, 10, 104⟩,
  ⟨747, 681, 4, 10, 108⟩,
  ⟨747, 682, 4, 10, 108⟩,
  ⟨747, 704, 4, 10, 94⟩,
  ⟨747, 705, 4, 10, 104⟩,
  ⟨747, 706, 4, 10, 104⟩,
  ⟨747, 712, 4, 10, 104⟩,
  ⟨747, 713, 4, 10, 108⟩,
  ⟨747, 714, 4, 10, 108⟩,
  ⟨747, 736, 2, 12, 96⟩,
  ⟨747, 737, 2, 12, 96⟩,
  ⟨747, 738, 2, 12, 96⟩,
  ⟨747, 744, 2, 12, 98⟩,
  ⟨747, 745, 0, 12, 98⟩,
  ⟨747, 746, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange747J1Keys : erdos1011PriceS10A7L5EdgeRange747J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange747J1Domain 747 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange747J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange747J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange747J1 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 680 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange747J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange747J1Keys erdos1011PriceS10A7L5EdgeRange747J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange747J1
