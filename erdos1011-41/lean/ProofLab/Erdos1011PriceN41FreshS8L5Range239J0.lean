import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range239J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 161))
def erdos1011PriceN41FreshS8L5Range239J0Table : List Erdos1011PriceWitness := [
  ⟨239, 1, 3, 1, 25⟩,
  ⟨239, 2, 3, 3, 26⟩,
  ⟨239, 4, 3, 3, 26⟩,
  ⟨239, 5, 3, 3, 42⟩,
  ⟨239, 8, 3, 1, 25⟩,
  ⟨239, 9, 3, 3, 42⟩,
  ⟨239, 10, 3, 3, 42⟩,
  ⟨239, 32, 3, 3, 26⟩,
  ⟨239, 33, 3, 3, 42⟩,
  ⟨239, 34, 3, 5, 44⟩,
  ⟨239, 36, 3, 5, 44⟩,
  ⟨239, 37, 2, 6, 56⟩,
  ⟨239, 40, 3, 3, 42⟩,
  ⟨239, 41, 3, 4, 56⟩,
  ⟨239, 42, 2, 6, 56⟩,
  ⟨239, 64, 3, 3, 26⟩,
  ⟨239, 65, 3, 3, 42⟩,
  ⟨239, 66, 3, 5, 44⟩,
  ⟨239, 68, 3, 5, 44⟩,
  ⟨239, 69, 2, 6, 56⟩,
  ⟨239, 72, 3, 3, 42⟩,
  ⟨239, 73, 3, 4, 56⟩,
  ⟨239, 74, 2, 6, 56⟩,
  ⟨239, 96, 2, 6, 42⟩,
  ⟨239, 97, 2, 6, 52⟩,
  ⟨239, 98, 2, 6, 52⟩,
  ⟨239, 100, 2, 6, 52⟩,
  ⟨239, 101, 2, 6, 62⟩,
  ⟨239, 104, 2, 6, 52⟩,
  ⟨239, 105, 2, 6, 62⟩,
  ⟨239, 106, 2, 6, 62⟩,
  ⟨239, 128, 3, 3, 26⟩,
  ⟨239, 129, 3, 3, 42⟩,
  ⟨239, 130, 3, 5, 44⟩,
  ⟨239, 132, 3, 5, 44⟩,
  ⟨239, 133, 2, 6, 56⟩,
  ⟨239, 136, 3, 3, 42⟩,
  ⟨239, 137, 3, 4, 56⟩,
  ⟨239, 138, 2, 6, 56⟩,
  ⟨239, 160, 2, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L5Range239J0Keys : erdos1011PriceN41FreshS8L5Range239J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range239J0Domain 239 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range239J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range239J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range239J0 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 240) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 161)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range239J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range239J0Keys erdos1011PriceN41FreshS8L5Range239J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range239J0

end ProofLab.Erdos1011N41
