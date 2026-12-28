import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range107Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range107Table : List Erdos1011PriceWitness := [
  ⟨107, 1, 6, 4, 34⟩,
  ⟨107, 2, 6, 4, 34⟩,
  ⟨107, 8, 6, 2, 32⟩,
  ⟨107, 9, 6, 4, 52⟩,
  ⟨107, 10, 6, 4, 52⟩,
  ⟨107, 32, 6, 6, 34⟩,
  ⟨107, 33, 4, 6, 52⟩,
  ⟨107, 34, 4, 6, 52⟩,
  ⟨107, 40, 4, 6, 52⟩,
  ⟨107, 41, 4, 6, 60⟩,
  ⟨107, 42, 4, 6, 60⟩,
  ⟨107, 64, 6, 6, 34⟩,
  ⟨107, 65, 4, 6, 52⟩,
  ⟨107, 66, 4, 6, 52⟩,
  ⟨107, 72, 4, 6, 52⟩,
  ⟨107, 73, 4, 6, 60⟩,
  ⟨107, 74, 4, 6, 60⟩,
  ⟨107, 96, 4, 8, 46⟩,
  ⟨107, 97, 2, 8, 52⟩,
  ⟨107, 98, 2, 8, 52⟩,
  ⟨107, 104, 2, 8, 54⟩,
  ⟨107, 105, 2, 8, 54⟩,
  ⟨107, 106, 2, 8, 54⟩,
  ⟨108, 4, 6, 6, 28⟩,
  ⟨108, 8, 6, 6, 28⟩,
  ⟨108, 32, 6, 6, 28⟩,
  ⟨108, 36, 6, 8, 42⟩,
  ⟨108, 40, 6, 8, 42⟩,
  ⟨108, 64, 6, 6, 28⟩,
  ⟨108, 68, 6, 8, 42⟩,
  ⟨108, 72, 6, 8, 42⟩,
  ⟨108, 96, 4, 8, 42⟩,
  ⟨108, 100, 4, 8, 46⟩,
  ⟨108, 104, 4, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L5Range107Keys : erdos1011PriceN41FreshS8L5Range107Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range107Domain 107 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range107Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range107Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range107 {R J : Nat}
    (hR : 107 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range107Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range107Keys erdos1011PriceN41FreshS8L5Range107Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range107

end ProofLab.Erdos1011N41
