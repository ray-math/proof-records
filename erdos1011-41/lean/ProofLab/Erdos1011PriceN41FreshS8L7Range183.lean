import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range183Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 4, 2, 28⟩,
  ⟨183, 2, 4, 4, 28⟩,
  ⟨183, 4, 4, 2, 28⟩,
  ⟨183, 5, 4, 4, 44⟩,
  ⟨183, 16, 4, 2, 28⟩,
  ⟨183, 17, 4, 4, 44⟩,
  ⟨183, 18, 3, 5, 44⟩,
  ⟨183, 20, 4, 4, 46⟩,
  ⟨183, 21, 4, 4, 56⟩,
  ⟨183, 32, 4, 2, 28⟩,
  ⟨183, 33, 4, 4, 46⟩,
  ⟨183, 34, 3, 5, 44⟩,
  ⟨183, 36, 4, 4, 44⟩,
  ⟨183, 37, 4, 4, 56⟩,
  ⟨183, 128, 4, 4, 28⟩,
  ⟨183, 129, 3, 5, 44⟩,
  ⟨183, 130, 2, 6, 42⟩,
  ⟨183, 132, 3, 5, 44⟩,
  ⟨183, 133, 2, 6, 52⟩,
  ⟨183, 144, 3, 5, 44⟩,
  ⟨183, 145, 2, 6, 50⟩,
  ⟨183, 146, 2, 6, 48⟩,
  ⟨183, 148, 2, 6, 54⟩,
  ⟨183, 149, 2, 6, 56⟩,
  ⟨183, 160, 3, 5, 44⟩,
  ⟨183, 161, 2, 6, 54⟩,
  ⟨183, 162, 2, 6, 48⟩,
  ⟨183, 164, 2, 6, 50⟩,
  ⟨183, 165, 2, 6, 56⟩,
  ⟨184, 8, 6, 4, 24⟩,
  ⟨184, 16, 6, 6, 24⟩,
  ⟨184, 32, 6, 4, 24⟩,
  ⟨184, 40, 6, 6, 36⟩,
  ⟨184, 128, 6, 6, 24⟩,
  ⟨184, 136, 4, 6, 38⟩,
  ⟨184, 144, 4, 8, 36⟩,
  ⟨184, 160, 4, 6, 38⟩,
  ⟨184, 168, 4, 8, 42⟩]

theorem erdos1011PriceN41FreshS8L7Range183Keys : erdos1011PriceN41FreshS8L7Range183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range183Domain 183 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range183Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 185) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range183Keys erdos1011PriceN41FreshS8L7Range183Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range183

end ProofLab.Erdos1011N41
