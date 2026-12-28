import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range254J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 162))
def erdos1011PriceN41FreshS8L5Range254J0Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 3, 1, 25⟩,
  ⟨254, 4, 3, 3, 26⟩,
  ⟨254, 8, 3, 3, 26⟩,
  ⟨254, 10, 3, 3, 42⟩,
  ⟨254, 16, 3, 1, 25⟩,
  ⟨254, 18, 3, 3, 42⟩,
  ⟨254, 20, 3, 3, 42⟩,
  ⟨254, 32, 3, 3, 26⟩,
  ⟨254, 34, 3, 3, 42⟩,
  ⟨254, 36, 3, 5, 44⟩,
  ⟨254, 40, 3, 5, 44⟩,
  ⟨254, 42, 2, 6, 56⟩,
  ⟨254, 48, 3, 3, 42⟩,
  ⟨254, 50, 3, 4, 56⟩,
  ⟨254, 52, 2, 6, 56⟩,
  ⟨254, 64, 3, 3, 26⟩,
  ⟨254, 66, 3, 3, 42⟩,
  ⟨254, 68, 3, 5, 44⟩,
  ⟨254, 72, 3, 5, 44⟩,
  ⟨254, 74, 2, 6, 56⟩,
  ⟨254, 80, 3, 3, 42⟩,
  ⟨254, 82, 3, 4, 56⟩,
  ⟨254, 84, 2, 6, 56⟩,
  ⟨254, 96, 2, 6, 42⟩,
  ⟨254, 98, 2, 6, 52⟩,
  ⟨254, 100, 2, 6, 52⟩,
  ⟨254, 104, 2, 6, 52⟩,
  ⟨254, 106, 2, 6, 62⟩,
  ⟨254, 112, 2, 6, 52⟩,
  ⟨254, 114, 2, 6, 62⟩,
  ⟨254, 116, 2, 6, 62⟩,
  ⟨254, 128, 3, 3, 26⟩,
  ⟨254, 130, 3, 3, 42⟩,
  ⟨254, 132, 3, 5, 44⟩,
  ⟨254, 136, 3, 5, 44⟩,
  ⟨254, 138, 2, 6, 56⟩,
  ⟨254, 144, 3, 3, 42⟩,
  ⟨254, 146, 3, 4, 56⟩,
  ⟨254, 148, 2, 6, 56⟩,
  ⟨254, 160, 2, 6, 42⟩]

theorem erdos1011PriceN41FreshS8L5Range254J0Keys : erdos1011PriceN41FreshS8L5Range254J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range254J0Domain 254 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range254J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range254J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range254J0 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 162)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range254J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range254J0Keys erdos1011PriceN41FreshS8L5Range254J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range254J0

end ProofLab.Erdos1011N41
