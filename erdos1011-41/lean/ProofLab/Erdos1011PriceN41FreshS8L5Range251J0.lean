import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range251J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 161))
def erdos1011PriceN41FreshS8L5Range251J0Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 3, 3, 26⟩,
  ⟨251, 2, 3, 1, 25⟩,
  ⟨251, 8, 3, 1, 25⟩,
  ⟨251, 9, 3, 3, 42⟩,
  ⟨251, 10, 3, 3, 42⟩,
  ⟨251, 16, 3, 3, 26⟩,
  ⟨251, 18, 3, 3, 42⟩,
  ⟨251, 32, 3, 3, 26⟩,
  ⟨251, 33, 3, 5, 44⟩,
  ⟨251, 34, 3, 3, 42⟩,
  ⟨251, 40, 3, 3, 42⟩,
  ⟨251, 41, 2, 6, 56⟩,
  ⟨251, 42, 3, 4, 56⟩,
  ⟨251, 48, 3, 5, 44⟩,
  ⟨251, 50, 2, 6, 56⟩,
  ⟨251, 64, 3, 3, 26⟩,
  ⟨251, 65, 3, 5, 44⟩,
  ⟨251, 66, 3, 3, 42⟩,
  ⟨251, 72, 3, 3, 42⟩,
  ⟨251, 73, 2, 6, 56⟩,
  ⟨251, 74, 3, 4, 56⟩,
  ⟨251, 80, 3, 5, 44⟩,
  ⟨251, 82, 2, 6, 56⟩,
  ⟨251, 96, 2, 6, 42⟩,
  ⟨251, 97, 2, 6, 52⟩,
  ⟨251, 98, 2, 6, 52⟩,
  ⟨251, 104, 2, 6, 52⟩,
  ⟨251, 105, 2, 6, 62⟩,
  ⟨251, 106, 2, 6, 62⟩,
  ⟨251, 112, 2, 6, 52⟩,
  ⟨251, 114, 2, 6, 62⟩,
  ⟨251, 128, 3, 3, 26⟩,
  ⟨251, 129, 3, 5, 44⟩,
  ⟨251, 130, 3, 3, 42⟩,
  ⟨251, 136, 3, 3, 42⟩,
  ⟨251, 137, 2, 6, 56⟩,
  ⟨251, 138, 3, 4, 56⟩,
  ⟨251, 144, 3, 5, 44⟩,
  ⟨251, 146, 2, 6, 56⟩,
  ⟨251, 160, 2, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L5Range251J0Keys : erdos1011PriceN41FreshS8L5Range251J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range251J0Domain 251 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range251J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range251J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range251J0 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 161)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range251J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range251J0Keys erdos1011PriceN41FreshS8L5Range251J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range251J0

end ProofLab.Erdos1011N41
