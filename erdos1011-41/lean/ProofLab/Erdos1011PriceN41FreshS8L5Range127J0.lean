import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range127J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 112))
def erdos1011PriceN41FreshS8L5Range127J0Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 3, 3, 28⟩,
  ⟨127, 2, 3, 3, 28⟩,
  ⟨127, 4, 3, 3, 28⟩,
  ⟨127, 5, 3, 5, 46⟩,
  ⟨127, 8, 3, 3, 28⟩,
  ⟨127, 9, 3, 5, 46⟩,
  ⟨127, 10, 3, 5, 46⟩,
  ⟨127, 16, 3, 3, 28⟩,
  ⟨127, 18, 3, 5, 46⟩,
  ⟨127, 20, 3, 5, 46⟩,
  ⟨127, 32, 3, 3, 28⟩,
  ⟨127, 33, 3, 5, 46⟩,
  ⟨127, 34, 3, 5, 46⟩,
  ⟨127, 36, 3, 5, 46⟩,
  ⟨127, 37, 3, 6, 61⟩,
  ⟨127, 40, 3, 5, 46⟩,
  ⟨127, 41, 3, 6, 61⟩,
  ⟨127, 42, 3, 6, 61⟩,
  ⟨127, 48, 3, 5, 46⟩,
  ⟨127, 50, 3, 6, 61⟩,
  ⟨127, 52, 3, 6, 61⟩,
  ⟨127, 64, 3, 3, 28⟩,
  ⟨127, 65, 3, 5, 46⟩,
  ⟨127, 66, 3, 5, 46⟩,
  ⟨127, 68, 3, 5, 46⟩,
  ⟨127, 69, 3, 6, 61⟩,
  ⟨127, 72, 3, 5, 46⟩,
  ⟨127, 73, 3, 6, 61⟩,
  ⟨127, 74, 3, 6, 61⟩,
  ⟨127, 80, 3, 5, 46⟩,
  ⟨127, 82, 3, 6, 61⟩,
  ⟨127, 84, 3, 6, 61⟩,
  ⟨127, 96, 3, 5, 46⟩,
  ⟨127, 97, 2, 6, 62⟩,
  ⟨127, 98, 2, 6, 62⟩,
  ⟨127, 100, 2, 6, 62⟩,
  ⟨127, 101, 2, 8, 68⟩,
  ⟨127, 104, 2, 6, 62⟩,
  ⟨127, 105, 2, 8, 68⟩,
  ⟨127, 106, 2, 8, 68⟩]

theorem erdos1011PriceN41FreshS8L5Range127J0Keys : erdos1011PriceN41FreshS8L5Range127J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range127J0Domain 127 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range127J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range127J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range127J0 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 128) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 112)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range127J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range127J0Keys erdos1011PriceN41FreshS8L5Range127J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range127J0

end ProofLab.Erdos1011N41
