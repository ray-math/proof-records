import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range239J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (161 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range239J1Table : List Erdos1011PriceWitness := [
  ⟨239, 161, 2, 6, 52⟩,
  ⟨239, 162, 2, 6, 52⟩,
  ⟨239, 164, 2, 6, 52⟩,
  ⟨239, 165, 2, 6, 62⟩,
  ⟨239, 168, 2, 6, 52⟩,
  ⟨239, 169, 2, 6, 62⟩,
  ⟨239, 170, 2, 6, 62⟩,
  ⟨239, 192, 2, 6, 42⟩,
  ⟨239, 193, 2, 6, 52⟩,
  ⟨239, 194, 2, 6, 52⟩,
  ⟨239, 196, 2, 6, 52⟩,
  ⟨239, 197, 2, 6, 62⟩,
  ⟨239, 200, 2, 6, 52⟩,
  ⟨239, 201, 2, 6, 62⟩,
  ⟨239, 202, 2, 6, 62⟩,
  ⟨239, 224, 2, 6, 52⟩,
  ⟨239, 225, 0, 10, 58⟩,
  ⟨239, 226, 0, 10, 58⟩,
  ⟨239, 228, 0, 10, 58⟩,
  ⟨239, 229, 0, 8, 62⟩,
  ⟨239, 232, 0, 10, 58⟩,
  ⟨239, 233, 0, 8, 62⟩,
  ⟨239, 234, 0, 8, 62⟩]

theorem erdos1011PriceN41FreshS8L5Range239J1Keys : erdos1011PriceN41FreshS8L5Range239J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range239J1Domain 239 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range239J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range239J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range239J1 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 240) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 161 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range239J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range239J1Keys erdos1011PriceN41FreshS8L5Range239J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range239J1

end ProofLab.Erdos1011N41
