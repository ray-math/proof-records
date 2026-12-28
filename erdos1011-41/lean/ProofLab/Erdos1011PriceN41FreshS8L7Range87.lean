import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range87Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range87Table : List Erdos1011PriceWitness := [
  ⟨87, 1, 6, 6, 34⟩,
  ⟨87, 2, 6, 6, 34⟩,
  ⟨87, 4, 6, 4, 34⟩,
  ⟨87, 5, 4, 6, 52⟩,
  ⟨87, 16, 6, 2, 32⟩,
  ⟨87, 17, 4, 6, 52⟩,
  ⟨87, 18, 4, 6, 52⟩,
  ⟨87, 20, 6, 4, 52⟩,
  ⟨87, 21, 4, 6, 60⟩,
  ⟨87, 64, 6, 4, 34⟩,
  ⟨87, 66, 4, 6, 52⟩,
  ⟨87, 68, 6, 6, 52⟩,
  ⟨87, 80, 6, 4, 52⟩,
  ⟨87, 82, 4, 6, 60⟩,
  ⟨87, 84, 6, 6, 60⟩,
  ⟨88, 8, 6, 8, 22⟩,
  ⟨88, 16, 6, 6, 24⟩,
  ⟨88, 64, 8, 6, 22⟩,
  ⟨88, 72, 6, 8, 30⟩,
  ⟨88, 80, 6, 8, 32⟩,
  ⟨89, 1, 6, 6, 28⟩,
  ⟨89, 8, 6, 6, 28⟩,
  ⟨89, 9, 4, 8, 40⟩,
  ⟨89, 16, 6, 6, 28⟩,
  ⟨89, 17, 6, 6, 42⟩,
  ⟨89, 64, 6, 6, 28⟩,
  ⟨89, 72, 6, 6, 42⟩,
  ⟨89, 80, 6, 6, 44⟩,
  ⟨90, 2, 6, 4, 28⟩,
  ⟨90, 8, 6, 6, 28⟩,
  ⟨90, 10, 6, 6, 42⟩,
  ⟨90, 16, 6, 6, 28⟩,
  ⟨90, 18, 6, 6, 40⟩,
  ⟨90, 64, 6, 4, 28⟩,
  ⟨90, 66, 6, 6, 40⟩,
  ⟨90, 72, 6, 6, 40⟩,
  ⟨90, 74, 6, 6, 44⟩,
  ⟨90, 80, 6, 6, 42⟩,
  ⟨90, 82, 6, 6, 44⟩]

theorem erdos1011PriceN41FreshS8L7Range87Keys : erdos1011PriceN41FreshS8L7Range87Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range87Domain 87 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range87Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range87Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range87 {R J : Nat}
    (hR : 87 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range87Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range87Keys erdos1011PriceN41FreshS8L7Range87Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range87

end ProofLab.Erdos1011N41
