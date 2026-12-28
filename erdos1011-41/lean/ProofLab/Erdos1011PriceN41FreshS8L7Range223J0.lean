import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range223J0Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 212))
def erdos1011PriceN41FreshS8L7Range223J0Table : List Erdos1011PriceWitness := [
  ⟨223, 1, 3, 3, 26⟩,
  ⟨223, 2, 3, 3, 26⟩,
  ⟨223, 4, 3, 3, 26⟩,
  ⟨223, 5, 3, 4, 44⟩,
  ⟨223, 8, 3, 3, 26⟩,
  ⟨223, 9, 2, 4, 42⟩,
  ⟨223, 10, 3, 4, 44⟩,
  ⟨223, 16, 3, 1, 25⟩,
  ⟨223, 17, 3, 3, 42⟩,
  ⟨223, 18, 3, 3, 42⟩,
  ⟨223, 20, 3, 3, 42⟩,
  ⟨223, 21, 2, 6, 56⟩,
  ⟨223, 64, 3, 1, 25⟩,
  ⟨223, 66, 3, 3, 42⟩,
  ⟨223, 68, 3, 3, 42⟩,
  ⟨223, 72, 3, 3, 42⟩,
  ⟨223, 74, 2, 6, 56⟩,
  ⟨223, 80, 3, 3, 42⟩,
  ⟨223, 82, 3, 4, 55⟩,
  ⟨223, 84, 3, 4, 55⟩,
  ⟨223, 128, 3, 3, 26⟩,
  ⟨223, 129, 2, 6, 40⟩,
  ⟨223, 130, 2, 4, 42⟩,
  ⟨223, 132, 2, 4, 42⟩,
  ⟨223, 133, 2, 6, 50⟩,
  ⟨223, 136, 2, 6, 40⟩,
  ⟨223, 137, 2, 6, 48⟩,
  ⟨223, 138, 2, 6, 50⟩,
  ⟨223, 144, 2, 4, 42⟩,
  ⟨223, 145, 2, 6, 50⟩,
  ⟨223, 146, 2, 6, 52⟩,
  ⟨223, 148, 2, 6, 52⟩,
  ⟨223, 149, 2, 6, 58⟩,
  ⟨223, 192, 2, 4, 42⟩,
  ⟨223, 194, 2, 6, 52⟩,
  ⟨223, 196, 2, 6, 52⟩,
  ⟨223, 200, 2, 6, 50⟩,
  ⟨223, 202, 2, 6, 58⟩,
  ⟨223, 208, 2, 4, 56⟩,
  ⟨223, 210, 2, 6, 60⟩]

theorem erdos1011PriceN41FreshS8L7Range223J0Keys : erdos1011PriceN41FreshS8L7Range223J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range223J0Domain 223 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range223J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range223J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range223J0 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hJrange : 0 ≤ J ∧ J < 212)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range223J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range223J0Keys erdos1011PriceN41FreshS8L7Range223J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range223J0

end ProofLab.Erdos1011N41
