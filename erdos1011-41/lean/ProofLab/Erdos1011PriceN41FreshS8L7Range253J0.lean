import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range253J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 212))
def erdos1011PriceN41FreshS8L7Range253J0Table : List Erdos1011PriceWitness := [
  ⟨253, 1, 3, 1, 25⟩,
  ⟨253, 4, 3, 1, 25⟩,
  ⟨253, 5, 3, 3, 42⟩,
  ⟨253, 8, 3, 3, 26⟩,
  ⟨253, 9, 3, 3, 42⟩,
  ⟨253, 16, 3, 3, 26⟩,
  ⟨253, 17, 3, 3, 42⟩,
  ⟨253, 20, 3, 3, 42⟩,
  ⟨253, 21, 3, 4, 55⟩,
  ⟨253, 32, 3, 3, 26⟩,
  ⟨253, 33, 3, 3, 42⟩,
  ⟨253, 36, 3, 3, 42⟩,
  ⟨253, 37, 3, 4, 55⟩,
  ⟨253, 40, 3, 4, 44⟩,
  ⟨253, 41, 2, 6, 56⟩,
  ⟨253, 64, 3, 3, 26⟩,
  ⟨253, 68, 3, 3, 42⟩,
  ⟨253, 72, 2, 4, 42⟩,
  ⟨253, 80, 3, 4, 44⟩,
  ⟨253, 84, 2, 6, 56⟩,
  ⟨253, 128, 3, 3, 26⟩,
  ⟨253, 129, 2, 4, 42⟩,
  ⟨253, 132, 2, 4, 42⟩,
  ⟨253, 133, 2, 4, 56⟩,
  ⟨253, 136, 2, 6, 40⟩,
  ⟨253, 137, 2, 6, 50⟩,
  ⟨253, 144, 2, 4, 42⟩,
  ⟨253, 145, 2, 6, 52⟩,
  ⟨253, 148, 2, 6, 52⟩,
  ⟨253, 149, 2, 6, 60⟩,
  ⟨253, 160, 2, 4, 42⟩,
  ⟨253, 161, 2, 6, 52⟩,
  ⟨253, 164, 2, 6, 52⟩,
  ⟨253, 165, 2, 6, 60⟩,
  ⟨253, 168, 2, 6, 50⟩,
  ⟨253, 169, 2, 6, 58⟩,
  ⟨253, 192, 2, 6, 40⟩,
  ⟨253, 196, 2, 6, 50⟩,
  ⟨253, 200, 2, 6, 48⟩,
  ⟨253, 208, 2, 6, 50⟩]

theorem erdos1011PriceN41FreshS8L7Range253J0Keys : erdos1011PriceN41FreshS8L7Range253J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range253J0Domain 253 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range253J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range253J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range253J0 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 212)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range253J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range253J0Keys erdos1011PriceN41FreshS8L7Range253J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range253J0

end ProofLab.Erdos1011N41
