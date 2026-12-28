import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange766J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (720 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange766J1Table : List Erdos1011PriceWitness := [
  ⟨766, 720, 3, 9, 106⟩,
  ⟨766, 722, 3, 10, 116⟩,
  ⟨766, 724, 3, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange766J1Keys : erdos1011PriceS10A6L7EdgeRange766J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange766J1Domain 766 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange766J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange766J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange766J1 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 720 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange766J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange766J1Keys erdos1011PriceS10A6L7EdgeRange766J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange766J1
