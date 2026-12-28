import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range251J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 210))
def erdos1011PriceN41FreshS8L7Range251J0Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 3, 3, 26⟩,
  ⟨251, 2, 3, 1, 25⟩,
  ⟨251, 8, 3, 1, 25⟩,
  ⟨251, 9, 3, 3, 42⟩,
  ⟨251, 10, 3, 3, 42⟩,
  ⟨251, 16, 3, 3, 26⟩,
  ⟨251, 17, 2, 4, 42⟩,
  ⟨251, 18, 3, 3, 42⟩,
  ⟨251, 32, 3, 3, 26⟩,
  ⟨251, 33, 3, 4, 44⟩,
  ⟨251, 34, 3, 3, 42⟩,
  ⟨251, 40, 3, 3, 42⟩,
  ⟨251, 41, 2, 6, 56⟩,
  ⟨251, 42, 3, 4, 55⟩,
  ⟨251, 64, 3, 3, 26⟩,
  ⟨251, 66, 3, 3, 42⟩,
  ⟨251, 72, 3, 3, 42⟩,
  ⟨251, 74, 3, 4, 55⟩,
  ⟨251, 80, 3, 4, 44⟩,
  ⟨251, 82, 2, 6, 56⟩,
  ⟨251, 128, 3, 3, 26⟩,
  ⟨251, 129, 2, 6, 40⟩,
  ⟨251, 130, 2, 4, 42⟩,
  ⟨251, 136, 2, 4, 42⟩,
  ⟨251, 137, 2, 6, 50⟩,
  ⟨251, 138, 2, 4, 56⟩,
  ⟨251, 144, 2, 6, 40⟩,
  ⟨251, 145, 2, 6, 48⟩,
  ⟨251, 146, 2, 6, 50⟩,
  ⟨251, 160, 2, 4, 42⟩,
  ⟨251, 161, 2, 6, 50⟩,
  ⟨251, 162, 2, 6, 52⟩,
  ⟨251, 168, 2, 6, 52⟩,
  ⟨251, 169, 2, 6, 58⟩,
  ⟨251, 170, 2, 6, 60⟩,
  ⟨251, 192, 2, 4, 42⟩,
  ⟨251, 194, 2, 6, 52⟩,
  ⟨251, 200, 2, 6, 52⟩,
  ⟨251, 202, 2, 6, 60⟩,
  ⟨251, 208, 2, 6, 50⟩]

theorem erdos1011PriceN41FreshS8L7Range251J0Keys : erdos1011PriceN41FreshS8L7Range251J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range251J0Domain 251 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range251J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range251J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range251J0 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 210)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range251J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range251J0Keys erdos1011PriceN41FreshS8L7Range251J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range251J0

end ProofLab.Erdos1011N41
