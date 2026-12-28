import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range153Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range153Table : List Erdos1011PriceWitness := [
  ⟨153, 1, 6, 4, 24⟩,
  ⟨153, 8, 6, 6, 24⟩,
  ⟨153, 9, 6, 6, 36⟩,
  ⟨153, 16, 6, 6, 24⟩,
  ⟨153, 17, 6, 6, 36⟩,
  ⟨153, 128, 6, 6, 24⟩,
  ⟨153, 129, 4, 6, 38⟩,
  ⟨153, 136, 4, 6, 38⟩,
  ⟨153, 137, 4, 8, 40⟩,
  ⟨153, 144, 4, 6, 38⟩,
  ⟨153, 145, 4, 8, 40⟩,
  ⟨154, 2, 6, 4, 24⟩,
  ⟨154, 8, 6, 4, 26⟩,
  ⟨154, 10, 6, 6, 38⟩,
  ⟨154, 16, 6, 6, 26⟩,
  ⟨154, 18, 6, 6, 38⟩,
  ⟨154, 128, 4, 6, 26⟩,
  ⟨154, 130, 4, 6, 36⟩,
  ⟨154, 136, 4, 6, 36⟩,
  ⟨154, 138, 4, 8, 40⟩,
  ⟨154, 144, 4, 8, 34⟩,
  ⟨154, 146, 4, 8, 38⟩,
  ⟨155, 1, 4, 4, 28⟩,
  ⟨155, 2, 4, 4, 28⟩,
  ⟨155, 8, 4, 4, 28⟩,
  ⟨155, 9, 4, 4, 42⟩,
  ⟨155, 10, 4, 4, 44⟩,
  ⟨155, 16, 4, 4, 28⟩,
  ⟨155, 17, 4, 6, 40⟩,
  ⟨155, 18, 4, 4, 42⟩,
  ⟨155, 128, 4, 6, 26⟩,
  ⟨155, 129, 4, 6, 40⟩,
  ⟨155, 130, 4, 6, 40⟩,
  ⟨155, 136, 4, 6, 40⟩,
  ⟨155, 137, 3, 6, 47⟩,
  ⟨155, 138, 3, 6, 50⟩,
  ⟨155, 144, 4, 6, 40⟩,
  ⟨155, 145, 3, 6, 46⟩,
  ⟨155, 146, 3, 6, 47⟩]

theorem erdos1011PriceN41FreshS8L7Range153Keys : erdos1011PriceN41FreshS8L7Range153Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range153Domain 153 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range153Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range153Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range153 {R J : Nat}
    (hR : 153 ≤ R ∧ R < 156) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range153Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range153Keys erdos1011PriceN41FreshS8L7Range153Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range153

end ProofLab.Erdos1011N41
