import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range177Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range177Table : List Erdos1011PriceWitness := [
  ⟨177, 1, 6, 4, 24⟩,
  ⟨177, 16, 6, 6, 26⟩,
  ⟨177, 17, 6, 6, 38⟩,
  ⟨177, 32, 6, 4, 26⟩,
  ⟨177, 33, 6, 6, 38⟩,
  ⟨177, 128, 4, 6, 26⟩,
  ⟨177, 129, 4, 6, 36⟩,
  ⟨177, 144, 4, 8, 34⟩,
  ⟨177, 145, 4, 8, 38⟩,
  ⟨177, 160, 4, 6, 36⟩,
  ⟨177, 161, 4, 8, 40⟩,
  ⟨178, 2, 6, 4, 24⟩,
  ⟨178, 16, 6, 6, 24⟩,
  ⟨178, 18, 6, 6, 36⟩,
  ⟨178, 32, 6, 6, 24⟩,
  ⟨178, 34, 6, 6, 36⟩,
  ⟨178, 128, 6, 6, 24⟩,
  ⟨178, 130, 4, 6, 38⟩,
  ⟨178, 144, 4, 6, 38⟩,
  ⟨178, 146, 4, 8, 40⟩,
  ⟨178, 160, 4, 6, 38⟩,
  ⟨178, 162, 4, 8, 40⟩,
  ⟨179, 1, 4, 4, 28⟩,
  ⟨179, 2, 4, 4, 28⟩,
  ⟨179, 16, 4, 4, 28⟩,
  ⟨179, 17, 4, 4, 42⟩,
  ⟨179, 18, 4, 6, 40⟩,
  ⟨179, 32, 4, 4, 28⟩,
  ⟨179, 33, 4, 4, 44⟩,
  ⟨179, 34, 4, 4, 42⟩,
  ⟨179, 128, 4, 6, 26⟩,
  ⟨179, 129, 4, 6, 40⟩,
  ⟨179, 130, 4, 6, 40⟩,
  ⟨179, 144, 4, 6, 40⟩,
  ⟨179, 145, 3, 6, 47⟩,
  ⟨179, 146, 3, 6, 46⟩,
  ⟨179, 160, 4, 6, 40⟩,
  ⟨179, 161, 3, 6, 50⟩,
  ⟨179, 162, 3, 6, 47⟩]

theorem erdos1011PriceN41FreshS8L7Range177Keys : erdos1011PriceN41FreshS8L7Range177Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range177Domain 177 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range177Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range177Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range177 {R J : Nat}
    (hR : 177 ≤ R ∧ R < 180) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range177Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range177Keys erdos1011PriceN41FreshS8L7Range177Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range177

end ProofLab.Erdos1011N41
