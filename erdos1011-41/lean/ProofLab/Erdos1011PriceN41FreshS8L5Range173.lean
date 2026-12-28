import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range173Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range173Table : List Erdos1011PriceWitness := [
  ⟨173, 1, 6, 2, 32⟩,
  ⟨173, 4, 6, 4, 34⟩,
  ⟨173, 5, 6, 4, 52⟩,
  ⟨173, 8, 6, 4, 34⟩,
  ⟨173, 9, 6, 4, 52⟩,
  ⟨173, 32, 6, 6, 34⟩,
  ⟨173, 33, 4, 6, 52⟩,
  ⟨173, 36, 4, 6, 52⟩,
  ⟨173, 37, 4, 6, 60⟩,
  ⟨173, 40, 4, 6, 52⟩,
  ⟨173, 41, 4, 6, 60⟩,
  ⟨173, 128, 6, 6, 34⟩,
  ⟨173, 129, 4, 6, 52⟩,
  ⟨173, 132, 4, 6, 52⟩,
  ⟨173, 133, 4, 6, 60⟩,
  ⟨173, 136, 4, 6, 52⟩,
  ⟨173, 137, 4, 6, 60⟩,
  ⟨173, 160, 4, 8, 46⟩,
  ⟨173, 161, 2, 8, 54⟩,
  ⟨173, 164, 2, 8, 52⟩,
  ⟨173, 165, 2, 8, 54⟩,
  ⟨173, 168, 2, 8, 52⟩,
  ⟨173, 169, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range173Keys : erdos1011PriceN41FreshS8L5Range173Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range173Domain 173 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range173Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range173Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range173 {R J : Nat}
    (hR : 173 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range173Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range173Keys erdos1011PriceN41FreshS8L5Range173Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range173

end ProofLab.Erdos1011N41
