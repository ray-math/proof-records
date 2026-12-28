import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range253J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 161))
def erdos1011PriceN41FreshS8L5Range253J0Table : List Erdos1011PriceWitness := [
  ⟨253, 1, 3, 1, 25⟩,
  ⟨253, 4, 3, 1, 25⟩,
  ⟨253, 5, 3, 3, 42⟩,
  ⟨253, 8, 3, 3, 26⟩,
  ⟨253, 9, 3, 3, 42⟩,
  ⟨253, 16, 3, 3, 26⟩,
  ⟨253, 20, 3, 3, 42⟩,
  ⟨253, 32, 3, 3, 26⟩,
  ⟨253, 33, 3, 3, 42⟩,
  ⟨253, 36, 3, 3, 42⟩,
  ⟨253, 37, 3, 4, 56⟩,
  ⟨253, 40, 3, 5, 44⟩,
  ⟨253, 41, 2, 6, 56⟩,
  ⟨253, 48, 3, 5, 44⟩,
  ⟨253, 52, 2, 6, 56⟩,
  ⟨253, 64, 3, 3, 26⟩,
  ⟨253, 65, 3, 3, 42⟩,
  ⟨253, 68, 3, 3, 42⟩,
  ⟨253, 69, 3, 4, 56⟩,
  ⟨253, 72, 3, 5, 44⟩,
  ⟨253, 73, 2, 6, 56⟩,
  ⟨253, 80, 3, 5, 44⟩,
  ⟨253, 84, 2, 6, 56⟩,
  ⟨253, 96, 2, 6, 42⟩,
  ⟨253, 97, 2, 6, 52⟩,
  ⟨253, 100, 2, 6, 52⟩,
  ⟨253, 101, 2, 6, 62⟩,
  ⟨253, 104, 2, 6, 52⟩,
  ⟨253, 105, 2, 6, 62⟩,
  ⟨253, 112, 2, 6, 52⟩,
  ⟨253, 116, 2, 6, 62⟩,
  ⟨253, 128, 3, 3, 26⟩,
  ⟨253, 129, 3, 3, 42⟩,
  ⟨253, 132, 3, 3, 42⟩,
  ⟨253, 133, 3, 4, 56⟩,
  ⟨253, 136, 3, 5, 44⟩,
  ⟨253, 137, 2, 6, 56⟩,
  ⟨253, 144, 3, 5, 44⟩,
  ⟨253, 148, 2, 6, 56⟩,
  ⟨253, 160, 2, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L5Range253J0Keys : erdos1011PriceN41FreshS8L5Range253J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range253J0Domain 253 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range253J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range253J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range253J0 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 161)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range253J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range253J0Keys erdos1011PriceN41FreshS8L5Range253J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range253J0

end ProofLab.Erdos1011N41
