import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange890J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (810 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange890J1Table : List Erdos1011PriceWitness := [
  ⟨890, 810, 4, 10, 108⟩,
  ⟨890, 816, 4, 10, 104⟩,
  ⟨890, 818, 4, 10, 108⟩,
  ⟨890, 832, 4, 10, 94⟩,
  ⟨890, 834, 4, 10, 104⟩,
  ⟨890, 840, 4, 10, 104⟩,
  ⟨890, 842, 4, 10, 108⟩,
  ⟨890, 848, 4, 10, 104⟩,
  ⟨890, 850, 4, 10, 108⟩,
  ⟨890, 864, 2, 12, 96⟩,
  ⟨890, 866, 2, 12, 98⟩,
  ⟨890, 872, 2, 12, 96⟩,
  ⟨890, 874, 0, 12, 98⟩,
  ⟨890, 880, 2, 12, 96⟩,
  ⟨890, 882, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange890J1Keys : erdos1011PriceS10A7L5EdgeRange890J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange890J1Domain 890 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange890J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange890J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange890J1 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 891) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 810 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange890J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange890J1Keys erdos1011PriceS10A7L5EdgeRange890J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange890J1
