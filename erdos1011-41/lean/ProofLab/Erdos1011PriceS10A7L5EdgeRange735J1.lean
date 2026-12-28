import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange735J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (709 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange735J1Table : List Erdos1011PriceWitness := [
  ⟨735, 709, 3, 12, 126⟩,
  ⟨735, 712, 4, 10, 114⟩,
  ⟨735, 713, 3, 12, 126⟩,
  ⟨735, 714, 3, 12, 126⟩,
  ⟨735, 720, 4, 10, 114⟩,
  ⟨735, 722, 3, 12, 126⟩,
  ⟨735, 724, 3, 12, 126⟩]

theorem erdos1011PriceS10A7L5EdgeRange735J1Keys : erdos1011PriceS10A7L5EdgeRange735J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange735J1Domain 735 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange735J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange735J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange735J1 {R J : Nat}
    (hR : 735 ≤ R ∧ R < 736) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 709 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange735J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange735J1Keys erdos1011PriceS10A7L5EdgeRange735J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange735J1
