import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range224Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range224Table : List Erdos1011PriceWitness := [
  ⟨224, 32, 6, 6, 20⟩,
  ⟨224, 64, 6, 6, 20⟩,
  ⟨224, 128, 6, 6, 20⟩,
  ⟨224, 160, 6, 8, 28⟩,
  ⟨224, 192, 6, 8, 28⟩,
  ⟨225, 1, 6, 4, 24⟩,
  ⟨225, 32, 6, 4, 24⟩,
  ⟨225, 33, 6, 6, 36⟩,
  ⟨225, 64, 6, 6, 24⟩,
  ⟨225, 128, 6, 6, 24⟩,
  ⟨225, 129, 4, 6, 38⟩,
  ⟨225, 160, 4, 6, 38⟩,
  ⟨225, 161, 4, 8, 42⟩,
  ⟨225, 192, 4, 8, 36⟩,
  ⟨226, 2, 6, 4, 24⟩,
  ⟨226, 32, 6, 6, 26⟩,
  ⟨226, 34, 6, 6, 38⟩,
  ⟨226, 64, 6, 4, 26⟩,
  ⟨226, 66, 6, 6, 38⟩,
  ⟨226, 128, 4, 6, 26⟩,
  ⟨226, 130, 4, 6, 36⟩,
  ⟨226, 160, 4, 8, 34⟩,
  ⟨226, 162, 4, 8, 38⟩,
  ⟨226, 192, 4, 6, 36⟩,
  ⟨226, 194, 4, 8, 40⟩,
  ⟨227, 1, 4, 4, 26⟩,
  ⟨227, 2, 4, 4, 26⟩,
  ⟨227, 32, 4, 4, 26⟩,
  ⟨227, 33, 4, 6, 40⟩,
  ⟨227, 34, 4, 4, 40⟩,
  ⟨227, 64, 4, 4, 26⟩,
  ⟨227, 66, 4, 6, 40⟩,
  ⟨227, 128, 4, 4, 26⟩,
  ⟨227, 129, 4, 6, 40⟩,
  ⟨227, 130, 4, 6, 40⟩,
  ⟨227, 160, 4, 6, 40⟩,
  ⟨227, 161, 3, 6, 50⟩,
  ⟨227, 162, 4, 6, 48⟩,
  ⟨227, 192, 4, 6, 40⟩,
  ⟨227, 194, 3, 6, 50⟩]

theorem erdos1011PriceN41FreshS8L7Range224Keys : erdos1011PriceN41FreshS8L7Range224Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range224Domain 224 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range224Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range224Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range224 {R J : Nat}
    (hR : 224 ≤ R ∧ R < 228) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range224Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range224Keys erdos1011PriceN41FreshS8L7Range224Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range224

end ProofLab.Erdos1011N41
