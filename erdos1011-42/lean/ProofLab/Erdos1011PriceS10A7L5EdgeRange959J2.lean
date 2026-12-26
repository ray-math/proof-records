import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange959J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (906 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange959J2Table : List Erdos1011PriceWitness := [
  ⟨959, 906, 2, 10, 116⟩,
  ⟨959, 912, 3, 8, 102⟩,
  ⟨959, 914, 2, 10, 116⟩,
  ⟨959, 916, 2, 10, 116⟩,
  ⟨959, 928, 2, 10, 100⟩,
  ⟨959, 929, 2, 10, 110⟩,
  ⟨959, 930, 2, 10, 110⟩,
  ⟨959, 932, 2, 10, 110⟩,
  ⟨959, 933, 1, 12, 118⟩,
  ⟨959, 936, 2, 10, 110⟩,
  ⟨959, 937, 1, 12, 118⟩,
  ⟨959, 938, 1, 12, 118⟩,
  ⟨959, 944, 2, 10, 110⟩,
  ⟨959, 946, 1, 12, 118⟩,
  ⟨959, 948, 1, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange959J2Keys : erdos1011PriceS10A7L5EdgeRange959J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange959J2Domain 959 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange959J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange959J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange959J2 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 906 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange959J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange959J2Keys erdos1011PriceS10A7L5EdgeRange959J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange959J2
