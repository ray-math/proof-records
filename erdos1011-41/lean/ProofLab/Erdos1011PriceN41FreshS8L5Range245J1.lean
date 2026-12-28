import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range245J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (212 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range245J1Table : List Erdos1011PriceWitness := [
  ⟨245, 212, 2, 8, 60⟩,
  ⟨245, 224, 2, 8, 48⟩,
  ⟨245, 225, 0, 10, 52⟩,
  ⟨245, 228, 0, 10, 52⟩,
  ⟨245, 229, 0, 8, 56⟩,
  ⟨245, 240, 0, 10, 52⟩,
  ⟨245, 244, 0, 8, 56⟩]

theorem erdos1011PriceN41FreshS8L5Range245J1Keys : erdos1011PriceN41FreshS8L5Range245J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range245J1Domain 245 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range245J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range245J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range245J1 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 212 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range245J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range245J1Keys erdos1011PriceN41FreshS8L5Range245J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range245J1

end ProofLab.Erdos1011N41
