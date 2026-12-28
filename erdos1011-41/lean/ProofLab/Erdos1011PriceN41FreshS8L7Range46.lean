import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range46Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 6, 6, 30⟩,
  ⟨46, 4, 6, 8, 28⟩,
  ⟨46, 8, 6, 6, 30⟩,
  ⟨46, 10, 6, 6, 44⟩,
  ⟨46, 32, 6, 4, 30⟩,
  ⟨46, 34, 6, 6, 42⟩,
  ⟨46, 36, 6, 8, 42⟩,
  ⟨46, 40, 6, 6, 44⟩,
  ⟨46, 42, 6, 8, 46⟩,
  ⟨47, 1, 6, 4, 34⟩,
  ⟨47, 2, 6, 6, 34⟩,
  ⟨47, 4, 6, 6, 34⟩,
  ⟨47, 5, 4, 6, 52⟩,
  ⟨47, 8, 6, 4, 34⟩,
  ⟨47, 9, 6, 6, 52⟩,
  ⟨47, 10, 4, 6, 52⟩,
  ⟨47, 32, 6, 2, 32⟩,
  ⟨47, 33, 6, 4, 52⟩,
  ⟨47, 34, 4, 6, 52⟩,
  ⟨47, 36, 4, 6, 52⟩,
  ⟨47, 37, 4, 6, 60⟩,
  ⟨47, 40, 6, 4, 52⟩,
  ⟨47, 41, 6, 6, 60⟩,
  ⟨47, 42, 4, 6, 60⟩,
  ⟨48, 16, 8, 8, 16⟩,
  ⟨48, 32, 8, 8, 16⟩,
  ⟨49, 1, 8, 6, 22⟩,
  ⟨49, 16, 6, 8, 22⟩,
  ⟨49, 17, 6, 8, 30⟩,
  ⟨49, 32, 6, 6, 24⟩,
  ⟨49, 33, 6, 8, 32⟩,
  ⟨50, 2, 8, 6, 24⟩,
  ⟨50, 16, 8, 8, 24⟩,
  ⟨50, 18, 6, 8, 32⟩,
  ⟨50, 32, 8, 8, 24⟩,
  ⟨50, 34, 6, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range46Keys : erdos1011PriceN41FreshS8L7Range46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range46Domain 46 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range46Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 51) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range46Keys erdos1011PriceN41FreshS8L7Range46Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range46

end ProofLab.Erdos1011N41
