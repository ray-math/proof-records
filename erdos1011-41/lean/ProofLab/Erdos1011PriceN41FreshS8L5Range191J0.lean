import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range191J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 176))
def erdos1011PriceN41FreshS8L5Range191J0Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 3, 3, 28⟩,
  ⟨191, 2, 3, 3, 28⟩,
  ⟨191, 4, 3, 3, 28⟩,
  ⟨191, 5, 3, 5, 46⟩,
  ⟨191, 8, 3, 3, 28⟩,
  ⟨191, 9, 3, 5, 46⟩,
  ⟨191, 10, 3, 5, 46⟩,
  ⟨191, 16, 3, 3, 28⟩,
  ⟨191, 18, 3, 5, 46⟩,
  ⟨191, 20, 3, 5, 46⟩,
  ⟨191, 32, 3, 3, 28⟩,
  ⟨191, 33, 3, 5, 46⟩,
  ⟨191, 34, 3, 5, 46⟩,
  ⟨191, 36, 3, 5, 46⟩,
  ⟨191, 37, 3, 6, 61⟩,
  ⟨191, 40, 3, 5, 46⟩,
  ⟨191, 41, 3, 6, 61⟩,
  ⟨191, 42, 3, 6, 61⟩,
  ⟨191, 48, 3, 5, 46⟩,
  ⟨191, 50, 3, 6, 61⟩,
  ⟨191, 52, 3, 6, 61⟩,
  ⟨191, 128, 3, 3, 28⟩,
  ⟨191, 129, 3, 5, 46⟩,
  ⟨191, 130, 3, 5, 46⟩,
  ⟨191, 132, 3, 5, 46⟩,
  ⟨191, 133, 3, 6, 61⟩,
  ⟨191, 136, 3, 5, 46⟩,
  ⟨191, 137, 3, 6, 61⟩,
  ⟨191, 138, 3, 6, 61⟩,
  ⟨191, 144, 3, 5, 46⟩,
  ⟨191, 146, 3, 6, 61⟩,
  ⟨191, 148, 3, 6, 61⟩,
  ⟨191, 160, 3, 5, 46⟩,
  ⟨191, 161, 2, 6, 62⟩,
  ⟨191, 162, 2, 6, 62⟩,
  ⟨191, 164, 2, 6, 62⟩,
  ⟨191, 165, 2, 8, 68⟩,
  ⟨191, 168, 2, 6, 62⟩,
  ⟨191, 169, 2, 8, 68⟩,
  ⟨191, 170, 2, 8, 68⟩]

theorem erdos1011PriceN41FreshS8L5Range191J0Keys : erdos1011PriceN41FreshS8L5Range191J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range191J0Domain 191 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range191J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range191J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range191J0 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 192) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 176)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range191J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range191J0Keys erdos1011PriceN41FreshS8L5Range191J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range191J0

end ProofLab.Erdos1011N41
