import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range255J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (229 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range255J1Table : List Erdos1011PriceWitness := [
  ⟨255, 229, 0, 8, 64⟩,
  ⟨255, 232, 0, 10, 60⟩,
  ⟨255, 233, 0, 8, 64⟩,
  ⟨255, 234, 0, 8, 64⟩,
  ⟨255, 240, 0, 10, 60⟩,
  ⟨255, 242, 0, 8, 64⟩,
  ⟨255, 244, 0, 8, 64⟩]

theorem erdos1011PriceS8L5Range255J1Keys : erdos1011PriceS8L5Range255J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range255J1Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range255J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range255J1Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range255J1 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 229 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS8L5Range255J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range255J1Keys erdos1011PriceS8L5Range255J1Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range255J1
