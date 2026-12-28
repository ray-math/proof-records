import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range254J1Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (162 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range254J1Table : List Erdos1011PriceWitness := [
  ⟨254, 162, 2, 6, 52⟩,
  ⟨254, 164, 2, 6, 52⟩,
  ⟨254, 168, 2, 6, 52⟩,
  ⟨254, 170, 2, 6, 62⟩,
  ⟨254, 176, 2, 6, 52⟩,
  ⟨254, 178, 2, 6, 62⟩,
  ⟨254, 180, 2, 6, 62⟩,
  ⟨254, 192, 2, 6, 42⟩,
  ⟨254, 194, 2, 6, 52⟩,
  ⟨254, 196, 2, 6, 52⟩,
  ⟨254, 200, 2, 6, 52⟩,
  ⟨254, 202, 2, 6, 62⟩,
  ⟨254, 208, 2, 6, 52⟩,
  ⟨254, 210, 2, 6, 62⟩,
  ⟨254, 212, 2, 6, 62⟩,
  ⟨254, 224, 2, 6, 52⟩,
  ⟨254, 226, 0, 10, 58⟩,
  ⟨254, 228, 0, 10, 58⟩,
  ⟨254, 232, 0, 10, 58⟩,
  ⟨254, 234, 0, 8, 62⟩,
  ⟨254, 240, 0, 10, 58⟩,
  ⟨254, 242, 0, 8, 62⟩,
  ⟨254, 244, 0, 8, 62⟩]

theorem erdos1011PriceN41FreshS8L5Range254J1Keys : erdos1011PriceN41FreshS8L5Range254J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range254J1Domain 254 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range254J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range254J1Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range254J1 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 162 ≤ J ∧ J < 256)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range254J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range254J1Keys erdos1011PriceN41FreshS8L5Range254J1Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range254J1

end ProofLab.Erdos1011N41
