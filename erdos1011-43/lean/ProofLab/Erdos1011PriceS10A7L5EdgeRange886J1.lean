import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange886J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (816 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange886J1Table : List Erdos1011PriceWitness := [
  ⟨886, 816, 4, 10, 104⟩,
  ⟨886, 818, 4, 10, 108⟩,
  ⟨886, 820, 4, 10, 108⟩,
  ⟨886, 832, 4, 10, 94⟩,
  ⟨886, 834, 4, 10, 104⟩,
  ⟨886, 836, 4, 10, 104⟩,
  ⟨886, 848, 4, 10, 104⟩,
  ⟨886, 850, 4, 10, 108⟩,
  ⟨886, 852, 4, 10, 108⟩,
  ⟨886, 864, 2, 12, 96⟩,
  ⟨886, 866, 2, 12, 96⟩,
  ⟨886, 868, 2, 12, 96⟩,
  ⟨886, 880, 2, 12, 98⟩,
  ⟨886, 882, 0, 12, 98⟩,
  ⟨886, 884, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange886J1Keys : erdos1011PriceS10A7L5EdgeRange886J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange886J1Domain 886 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange886J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange886J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange886J1 {R J : Nat}
    (hR : 886 ≤ R ∧ R < 887) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 816 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange886J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange886J1Keys erdos1011PriceS10A7L5EdgeRange886J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange886J1
