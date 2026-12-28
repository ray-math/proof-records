import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range247J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 161))
def erdos1011PriceN41FreshS8L5Range247J0Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 3, 3, 26⟩,
  ⟨247, 2, 3, 3, 26⟩,
  ⟨247, 4, 3, 1, 25⟩,
  ⟨247, 5, 3, 3, 42⟩,
  ⟨247, 16, 3, 1, 25⟩,
  ⟨247, 18, 3, 3, 42⟩,
  ⟨247, 20, 3, 3, 42⟩,
  ⟨247, 32, 3, 3, 26⟩,
  ⟨247, 33, 3, 5, 44⟩,
  ⟨247, 34, 3, 5, 44⟩,
  ⟨247, 36, 3, 3, 42⟩,
  ⟨247, 37, 2, 6, 56⟩,
  ⟨247, 48, 3, 3, 42⟩,
  ⟨247, 50, 2, 6, 56⟩,
  ⟨247, 52, 3, 4, 56⟩,
  ⟨247, 64, 3, 3, 26⟩,
  ⟨247, 65, 3, 5, 44⟩,
  ⟨247, 66, 3, 5, 44⟩,
  ⟨247, 68, 3, 3, 42⟩,
  ⟨247, 69, 2, 6, 56⟩,
  ⟨247, 80, 3, 3, 42⟩,
  ⟨247, 82, 2, 6, 56⟩,
  ⟨247, 84, 3, 4, 56⟩,
  ⟨247, 96, 2, 6, 42⟩,
  ⟨247, 97, 2, 6, 52⟩,
  ⟨247, 98, 2, 6, 52⟩,
  ⟨247, 100, 2, 6, 52⟩,
  ⟨247, 101, 2, 6, 62⟩,
  ⟨247, 112, 2, 6, 52⟩,
  ⟨247, 114, 2, 6, 62⟩,
  ⟨247, 116, 2, 6, 62⟩,
  ⟨247, 128, 3, 3, 26⟩,
  ⟨247, 129, 3, 5, 44⟩,
  ⟨247, 130, 3, 5, 44⟩,
  ⟨247, 132, 3, 3, 42⟩,
  ⟨247, 133, 2, 6, 56⟩,
  ⟨247, 144, 3, 3, 42⟩,
  ⟨247, 146, 2, 6, 56⟩,
  ⟨247, 148, 3, 4, 56⟩,
  ⟨247, 160, 2, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L5Range247J0Keys : erdos1011PriceN41FreshS8L5Range247J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range247J0Domain 247 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range247J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range247J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range247J0 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 248) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 161)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range247J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range247J0Keys erdos1011PriceN41FreshS8L5Range247J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range247J0

end ProofLab.Erdos1011N41
