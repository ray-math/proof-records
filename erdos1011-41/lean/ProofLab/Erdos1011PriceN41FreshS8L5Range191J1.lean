import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range191J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (176 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range191J1Table : List Erdos1011PriceWitness := [
  ⟨191, 176, 2, 6, 62⟩,
  ⟨191, 178, 2, 8, 68⟩,
  ⟨191, 180, 2, 8, 68⟩]

theorem erdos1011PriceN41FreshS8L5Range191J1Keys : erdos1011PriceN41FreshS8L5Range191J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range191J1Domain 191 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range191J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range191J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range191J1 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 192) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 176 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range191J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range191J1Keys erdos1011PriceN41FreshS8L5Range191J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range191J1

end ProofLab.Erdos1011N41
