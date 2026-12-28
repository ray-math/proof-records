import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range254J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 212))
def erdos1011PriceN41FreshS8L7Range254J0Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 3, 1, 25⟩,
  ⟨254, 4, 3, 3, 26⟩,
  ⟨254, 8, 3, 3, 26⟩,
  ⟨254, 10, 3, 3, 42⟩,
  ⟨254, 16, 3, 3, 26⟩,
  ⟨254, 18, 3, 3, 42⟩,
  ⟨254, 20, 3, 4, 44⟩,
  ⟨254, 32, 3, 3, 26⟩,
  ⟨254, 34, 3, 3, 42⟩,
  ⟨254, 36, 2, 4, 42⟩,
  ⟨254, 40, 3, 4, 44⟩,
  ⟨254, 42, 2, 6, 56⟩,
  ⟨254, 64, 3, 1, 25⟩,
  ⟨254, 66, 3, 3, 42⟩,
  ⟨254, 68, 3, 3, 42⟩,
  ⟨254, 72, 3, 3, 42⟩,
  ⟨254, 74, 3, 4, 55⟩,
  ⟨254, 80, 3, 3, 42⟩,
  ⟨254, 82, 3, 4, 55⟩,
  ⟨254, 84, 2, 6, 56⟩,
  ⟨254, 128, 3, 3, 26⟩,
  ⟨254, 130, 2, 4, 42⟩,
  ⟨254, 132, 2, 6, 40⟩,
  ⟨254, 136, 2, 4, 42⟩,
  ⟨254, 138, 2, 6, 52⟩,
  ⟨254, 144, 2, 4, 42⟩,
  ⟨254, 146, 2, 6, 52⟩,
  ⟨254, 148, 2, 6, 50⟩,
  ⟨254, 160, 2, 6, 40⟩,
  ⟨254, 162, 2, 6, 50⟩,
  ⟨254, 164, 2, 6, 48⟩,
  ⟨254, 168, 2, 6, 50⟩,
  ⟨254, 170, 2, 6, 58⟩,
  ⟨254, 192, 2, 4, 42⟩,
  ⟨254, 194, 2, 4, 56⟩,
  ⟨254, 196, 2, 6, 50⟩,
  ⟨254, 200, 2, 6, 52⟩,
  ⟨254, 202, 2, 6, 60⟩,
  ⟨254, 208, 2, 6, 52⟩,
  ⟨254, 210, 2, 6, 60⟩]

theorem erdos1011PriceN41FreshS8L7Range254J0Keys : erdos1011PriceN41FreshS8L7Range254J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range254J0Domain 254 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range254J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range254J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range254J0 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 212)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range254J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range254J0Keys erdos1011PriceN41FreshS8L7Range254J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range254J0

end ProofLab.Erdos1011N41
