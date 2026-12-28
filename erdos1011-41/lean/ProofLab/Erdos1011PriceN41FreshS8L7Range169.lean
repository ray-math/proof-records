import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range169Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range169Table : List Erdos1011PriceWitness := [
  ⟨169, 1, 6, 4, 28⟩,
  ⟨169, 8, 6, 4, 28⟩,
  ⟨169, 9, 6, 4, 40⟩,
  ⟨169, 32, 6, 4, 26⟩,
  ⟨169, 33, 6, 4, 40⟩,
  ⟨169, 40, 6, 4, 40⟩,
  ⟨169, 41, 6, 6, 40⟩,
  ⟨169, 128, 4, 8, 24⟩,
  ⟨169, 129, 4, 8, 34⟩,
  ⟨169, 136, 4, 8, 34⟩,
  ⟨169, 137, 0, 8, 34⟩,
  ⟨169, 160, 4, 6, 36⟩,
  ⟨169, 161, 2, 8, 38⟩,
  ⟨169, 168, 2, 8, 38⟩,
  ⟨169, 169, 0, 8, 32⟩,
  ⟨170, 2, 6, 4, 28⟩,
  ⟨170, 8, 6, 4, 26⟩,
  ⟨170, 10, 6, 4, 40⟩,
  ⟨170, 32, 6, 4, 28⟩,
  ⟨170, 34, 6, 4, 40⟩,
  ⟨170, 40, 6, 4, 40⟩,
  ⟨170, 42, 6, 6, 40⟩,
  ⟨170, 128, 4, 8, 24⟩,
  ⟨170, 130, 4, 8, 34⟩,
  ⟨170, 136, 4, 6, 36⟩,
  ⟨170, 138, 2, 8, 38⟩,
  ⟨170, 160, 4, 8, 34⟩,
  ⟨170, 162, 0, 8, 34⟩,
  ⟨170, 168, 2, 8, 38⟩,
  ⟨170, 170, 0, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range169Keys : erdos1011PriceN41FreshS8L7Range169Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range169Domain 169 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range169Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range169Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range169 {R J : Nat}
    (hR : 169 ≤ R ∧ R < 171) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range169Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range169Keys erdos1011PriceN41FreshS8L7Range169Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range169

end ProofLab.Erdos1011N41
