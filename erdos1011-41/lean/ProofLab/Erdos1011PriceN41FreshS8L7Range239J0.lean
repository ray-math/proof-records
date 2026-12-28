import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range239J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 202))
def erdos1011PriceN41FreshS8L7Range239J0Table : List Erdos1011PriceWitness := [
  ⟨239, 1, 3, 3, 26⟩,
  ⟨239, 2, 3, 3, 26⟩,
  ⟨239, 4, 3, 3, 26⟩,
  ⟨239, 5, 3, 4, 44⟩,
  ⟨239, 8, 3, 1, 25⟩,
  ⟨239, 9, 3, 3, 42⟩,
  ⟨239, 10, 3, 3, 42⟩,
  ⟨239, 32, 3, 1, 25⟩,
  ⟨239, 33, 3, 3, 42⟩,
  ⟨239, 34, 3, 3, 42⟩,
  ⟨239, 36, 3, 3, 42⟩,
  ⟨239, 37, 2, 6, 56⟩,
  ⟨239, 40, 3, 3, 42⟩,
  ⟨239, 41, 3, 4, 55⟩,
  ⟨239, 42, 3, 4, 55⟩,
  ⟨239, 64, 3, 3, 26⟩,
  ⟨239, 66, 3, 4, 44⟩,
  ⟨239, 68, 2, 4, 42⟩,
  ⟨239, 72, 3, 3, 42⟩,
  ⟨239, 74, 2, 6, 56⟩,
  ⟨239, 128, 3, 3, 26⟩,
  ⟨239, 129, 2, 4, 42⟩,
  ⟨239, 130, 2, 4, 42⟩,
  ⟨239, 132, 2, 6, 40⟩,
  ⟨239, 133, 2, 6, 50⟩,
  ⟨239, 136, 2, 4, 42⟩,
  ⟨239, 137, 2, 6, 52⟩,
  ⟨239, 138, 2, 6, 52⟩,
  ⟨239, 160, 2, 4, 42⟩,
  ⟨239, 161, 2, 6, 52⟩,
  ⟨239, 162, 2, 6, 52⟩,
  ⟨239, 164, 2, 6, 50⟩,
  ⟨239, 165, 2, 6, 58⟩,
  ⟨239, 168, 2, 4, 56⟩,
  ⟨239, 169, 2, 6, 60⟩,
  ⟨239, 170, 2, 6, 60⟩,
  ⟨239, 192, 2, 6, 40⟩,
  ⟨239, 194, 2, 6, 50⟩,
  ⟨239, 196, 2, 6, 48⟩,
  ⟨239, 200, 2, 6, 50⟩]

theorem erdos1011PriceN41FreshS8L7Range239J0Keys : erdos1011PriceN41FreshS8L7Range239J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range239J0Domain 239 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range239J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range239J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range239J0 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 240) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 202)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range239J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range239J0Keys erdos1011PriceN41FreshS8L7Range239J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range239J0

end ProofLab.Erdos1011N41
