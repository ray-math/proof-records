import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range247J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (161 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range247J1Table : List Erdos1011PriceWitness := [
  ⟨247, 161, 2, 6, 52⟩,
  ⟨247, 162, 2, 6, 52⟩,
  ⟨247, 164, 2, 6, 52⟩,
  ⟨247, 165, 2, 6, 62⟩,
  ⟨247, 176, 2, 6, 52⟩,
  ⟨247, 178, 2, 6, 62⟩,
  ⟨247, 180, 2, 6, 62⟩,
  ⟨247, 192, 2, 6, 42⟩,
  ⟨247, 193, 2, 6, 52⟩,
  ⟨247, 194, 2, 6, 52⟩,
  ⟨247, 196, 2, 6, 52⟩,
  ⟨247, 197, 2, 6, 62⟩,
  ⟨247, 208, 2, 6, 52⟩,
  ⟨247, 210, 2, 6, 62⟩,
  ⟨247, 212, 2, 6, 62⟩,
  ⟨247, 224, 2, 6, 52⟩,
  ⟨247, 225, 0, 10, 58⟩,
  ⟨247, 226, 0, 10, 58⟩,
  ⟨247, 228, 0, 10, 58⟩,
  ⟨247, 229, 0, 8, 62⟩,
  ⟨247, 240, 0, 10, 58⟩,
  ⟨247, 242, 0, 8, 62⟩,
  ⟨247, 244, 0, 8, 62⟩]

theorem erdos1011PriceN41FreshS8L5Range247J1Keys : erdos1011PriceN41FreshS8L5Range247J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range247J1Domain 247 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range247J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range247J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range247J1 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 248) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 161 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range247J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range247J1Keys erdos1011PriceN41FreshS8L5Range247J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range247J1

end ProofLab.Erdos1011N41
