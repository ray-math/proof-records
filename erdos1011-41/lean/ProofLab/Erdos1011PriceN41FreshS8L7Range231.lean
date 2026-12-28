import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range231Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 4, 4, 24⟩,
  ⟨231, 2, 4, 4, 24⟩,
  ⟨231, 4, 4, 2, 24⟩,
  ⟨231, 5, 3, 4, 42⟩,
  ⟨231, 32, 4, 2, 24⟩,
  ⟨231, 33, 3, 4, 42⟩,
  ⟨231, 34, 3, 4, 42⟩,
  ⟨231, 36, 3, 4, 40⟩,
  ⟨231, 37, 3, 5, 51⟩,
  ⟨231, 64, 4, 4, 24⟩,
  ⟨231, 66, 3, 5, 42⟩,
  ⟨231, 68, 3, 4, 42⟩,
  ⟨231, 128, 4, 4, 24⟩,
  ⟨231, 129, 3, 5, 42⟩,
  ⟨231, 130, 3, 5, 42⟩,
  ⟨231, 132, 3, 5, 42⟩,
  ⟨231, 133, 3, 6, 52⟩,
  ⟨231, 160, 3, 5, 42⟩,
  ⟨231, 161, 3, 6, 52⟩,
  ⟨231, 162, 2, 6, 52⟩,
  ⟨231, 164, 3, 5, 51⟩,
  ⟨231, 165, 2, 6, 58⟩,
  ⟨231, 192, 3, 5, 42⟩,
  ⟨231, 194, 2, 6, 52⟩,
  ⟨231, 196, 2, 6, 52⟩,
  ⟨232, 8, 6, 4, 24⟩,
  ⟨232, 32, 6, 4, 26⟩,
  ⟨232, 40, 6, 6, 38⟩,
  ⟨232, 64, 6, 6, 26⟩,
  ⟨232, 72, 6, 6, 38⟩,
  ⟨232, 128, 4, 6, 26⟩,
  ⟨232, 136, 4, 6, 36⟩,
  ⟨232, 160, 4, 6, 36⟩,
  ⟨232, 168, 4, 8, 40⟩,
  ⟨232, 192, 4, 8, 34⟩,
  ⟨232, 200, 4, 8, 38⟩]

theorem erdos1011PriceN41FreshS8L7Range231Keys : erdos1011PriceN41FreshS8L7Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range231Domain 231 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range231Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 233) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range231Keys erdos1011PriceN41FreshS8L7Range231Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range231

end ProofLab.Erdos1011N41
