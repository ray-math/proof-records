import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range160Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range160Table : List Erdos1011PriceWitness := [
  ⟨160, 32, 8, 6, 14⟩,
  ⟨160, 128, 6, 8, 14⟩,
  ⟨160, 160, 0, 8, 16⟩,
  ⟨161, 1, 8, 4, 22⟩,
  ⟨161, 32, 8, 4, 22⟩,
  ⟨161, 33, 8, 6, 28⟩,
  ⟨161, 128, 4, 8, 20⟩,
  ⟨161, 129, 4, 8, 26⟩,
  ⟨161, 160, 4, 8, 26⟩,
  ⟨161, 161, 0, 8, 24⟩,
  ⟨162, 2, 6, 6, 22⟩,
  ⟨162, 32, 6, 6, 22⟩,
  ⟨162, 34, 6, 6, 28⟩,
  ⟨162, 128, 6, 8, 20⟩,
  ⟨162, 130, 4, 8, 28⟩,
  ⟨162, 160, 4, 8, 28⟩,
  ⟨162, 162, 0, 8, 24⟩,
  ⟨163, 1, 6, 4, 26⟩,
  ⟨163, 2, 6, 6, 26⟩,
  ⟨163, 32, 6, 4, 24⟩,
  ⟨163, 33, 6, 6, 38⟩,
  ⟨163, 34, 6, 6, 38⟩,
  ⟨163, 128, 4, 6, 26⟩,
  ⟨163, 129, 4, 6, 36⟩,
  ⟨163, 130, 4, 8, 34⟩,
  ⟨163, 160, 4, 6, 36⟩,
  ⟨163, 161, 4, 8, 40⟩,
  ⟨163, 162, 4, 8, 38⟩,
  ⟨164, 4, 6, 6, 22⟩,
  ⟨164, 32, 6, 6, 22⟩,
  ⟨164, 36, 6, 6, 28⟩,
  ⟨164, 128, 6, 8, 20⟩,
  ⟨164, 132, 4, 8, 28⟩,
  ⟨164, 160, 4, 8, 28⟩,
  ⟨164, 164, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range160Keys : erdos1011PriceN41FreshS8L7Range160Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range160Domain 160 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range160Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range160Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range160 {R J : Nat}
    (hR : 160 ≤ R ∧ R < 165) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range160Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range160Keys erdos1011PriceN41FreshS8L7Range160Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range160

end ProofLab.Erdos1011N41
