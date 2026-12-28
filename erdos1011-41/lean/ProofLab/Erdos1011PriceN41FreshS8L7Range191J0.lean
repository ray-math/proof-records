import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range191J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 170))
def erdos1011PriceN41FreshS8L7Range191J0Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 3, 1, 25⟩,
  ⟨191, 2, 3, 3, 26⟩,
  ⟨191, 4, 3, 3, 26⟩,
  ⟨191, 5, 3, 3, 42⟩,
  ⟨191, 8, 3, 3, 26⟩,
  ⟨191, 9, 3, 3, 42⟩,
  ⟨191, 10, 3, 4, 44⟩,
  ⟨191, 16, 3, 3, 26⟩,
  ⟨191, 17, 3, 3, 42⟩,
  ⟨191, 18, 2, 4, 42⟩,
  ⟨191, 20, 3, 4, 44⟩,
  ⟨191, 21, 2, 6, 56⟩,
  ⟨191, 32, 3, 1, 25⟩,
  ⟨191, 33, 3, 3, 42⟩,
  ⟨191, 34, 3, 3, 42⟩,
  ⟨191, 36, 3, 3, 42⟩,
  ⟨191, 37, 3, 4, 55⟩,
  ⟨191, 40, 3, 3, 42⟩,
  ⟨191, 41, 3, 4, 55⟩,
  ⟨191, 42, 2, 6, 56⟩,
  ⟨191, 128, 3, 3, 26⟩,
  ⟨191, 129, 2, 4, 42⟩,
  ⟨191, 130, 2, 6, 40⟩,
  ⟨191, 132, 2, 4, 42⟩,
  ⟨191, 133, 2, 6, 52⟩,
  ⟨191, 136, 2, 4, 42⟩,
  ⟨191, 137, 2, 6, 52⟩,
  ⟨191, 138, 2, 6, 50⟩,
  ⟨191, 144, 2, 6, 40⟩,
  ⟨191, 145, 2, 6, 50⟩,
  ⟨191, 146, 2, 6, 48⟩,
  ⟨191, 148, 2, 6, 50⟩,
  ⟨191, 149, 2, 6, 58⟩,
  ⟨191, 160, 2, 4, 42⟩,
  ⟨191, 161, 2, 4, 56⟩,
  ⟨191, 162, 2, 6, 50⟩,
  ⟨191, 164, 2, 6, 52⟩,
  ⟨191, 165, 2, 6, 60⟩,
  ⟨191, 168, 2, 6, 52⟩,
  ⟨191, 169, 2, 6, 60⟩]

theorem erdos1011PriceN41FreshS8L7Range191J0Keys : erdos1011PriceN41FreshS8L7Range191J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range191J0Domain 191 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range191J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range191J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range191J0 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 192) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 170)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range191J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range191J0Keys erdos1011PriceN41FreshS8L7Range191J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range191J0

end ProofLab.Erdos1011N41
