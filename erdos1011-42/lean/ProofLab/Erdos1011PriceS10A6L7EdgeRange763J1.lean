import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange763J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (714 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange763J1Table : List Erdos1011PriceWitness := [
  ⟨763, 714, 3, 10, 116⟩,
  ⟨763, 720, 3, 10, 104⟩,
  ⟨763, 722, 3, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange763J1Keys : erdos1011PriceS10A6L7EdgeRange763J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange763J1Domain 763 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange763J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange763J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange763J1 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 714 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange763J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange763J1Keys erdos1011PriceS10A6L7EdgeRange763J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange763J1
