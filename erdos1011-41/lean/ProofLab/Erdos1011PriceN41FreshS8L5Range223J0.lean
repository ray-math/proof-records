import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range223J0Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 208))
def erdos1011PriceN41FreshS8L5Range223J0Table : List Erdos1011PriceWitness := [
  ⟨223, 1, 3, 3, 28⟩,
  ⟨223, 2, 3, 3, 28⟩,
  ⟨223, 4, 3, 3, 28⟩,
  ⟨223, 5, 3, 5, 46⟩,
  ⟨223, 8, 3, 3, 28⟩,
  ⟨223, 9, 3, 5, 46⟩,
  ⟨223, 10, 3, 5, 46⟩,
  ⟨223, 16, 3, 3, 28⟩,
  ⟨223, 18, 3, 5, 46⟩,
  ⟨223, 20, 3, 5, 46⟩,
  ⟨223, 64, 3, 3, 28⟩,
  ⟨223, 65, 3, 5, 46⟩,
  ⟨223, 66, 3, 5, 46⟩,
  ⟨223, 68, 3, 5, 46⟩,
  ⟨223, 69, 3, 6, 61⟩,
  ⟨223, 72, 3, 5, 46⟩,
  ⟨223, 73, 3, 6, 61⟩,
  ⟨223, 74, 3, 6, 61⟩,
  ⟨223, 80, 3, 5, 46⟩,
  ⟨223, 82, 3, 6, 61⟩,
  ⟨223, 84, 3, 6, 61⟩,
  ⟨223, 128, 3, 3, 28⟩,
  ⟨223, 129, 3, 5, 46⟩,
  ⟨223, 130, 3, 5, 46⟩,
  ⟨223, 132, 3, 5, 46⟩,
  ⟨223, 133, 3, 6, 61⟩,
  ⟨223, 136, 3, 5, 46⟩,
  ⟨223, 137, 3, 6, 61⟩,
  ⟨223, 138, 3, 6, 61⟩,
  ⟨223, 144, 3, 5, 46⟩,
  ⟨223, 146, 3, 6, 61⟩,
  ⟨223, 148, 3, 6, 61⟩,
  ⟨223, 192, 3, 5, 46⟩,
  ⟨223, 193, 2, 6, 62⟩,
  ⟨223, 194, 2, 6, 62⟩,
  ⟨223, 196, 2, 6, 62⟩,
  ⟨223, 197, 2, 8, 68⟩,
  ⟨223, 200, 2, 6, 62⟩,
  ⟨223, 201, 2, 8, 68⟩,
  ⟨223, 202, 2, 8, 68⟩]

theorem erdos1011PriceN41FreshS8L5Range223J0Keys : erdos1011PriceN41FreshS8L5Range223J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range223J0Domain 223 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range223J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range223J0Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range223J0 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hJrange : 0 ≤ J ∧ J < 208)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range223J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range223J0Keys erdos1011PriceN41FreshS8L5Range223J0Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range223J0

end ProofLab.Erdos1011N41
