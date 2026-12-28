import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range253J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (161 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range253J1Table : List Erdos1011PriceWitness := [
  ⟨253, 161, 2, 6, 52⟩,
  ⟨253, 164, 2, 6, 52⟩,
  ⟨253, 165, 2, 6, 62⟩,
  ⟨253, 168, 2, 6, 52⟩,
  ⟨253, 169, 2, 6, 62⟩,
  ⟨253, 176, 2, 6, 52⟩,
  ⟨253, 180, 2, 6, 62⟩,
  ⟨253, 192, 2, 6, 42⟩,
  ⟨253, 193, 2, 6, 52⟩,
  ⟨253, 196, 2, 6, 52⟩,
  ⟨253, 197, 2, 6, 62⟩,
  ⟨253, 200, 2, 6, 52⟩,
  ⟨253, 201, 2, 6, 62⟩,
  ⟨253, 208, 2, 6, 52⟩,
  ⟨253, 212, 2, 6, 62⟩,
  ⟨253, 224, 2, 6, 52⟩,
  ⟨253, 225, 0, 10, 58⟩,
  ⟨253, 228, 0, 10, 58⟩,
  ⟨253, 229, 0, 8, 62⟩,
  ⟨253, 232, 0, 10, 58⟩,
  ⟨253, 233, 0, 8, 62⟩,
  ⟨253, 240, 0, 10, 58⟩,
  ⟨253, 244, 0, 8, 62⟩]

theorem erdos1011PriceN41FreshS8L5Range253J1Keys : erdos1011PriceN41FreshS8L5Range253J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range253J1Domain 253 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range253J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range253J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range253J1 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 161 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range253J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range253J1Keys erdos1011PriceN41FreshS8L5Range253J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range253J1

end ProofLab.Erdos1011N41
