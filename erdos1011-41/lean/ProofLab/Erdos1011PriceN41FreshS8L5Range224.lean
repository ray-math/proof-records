import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range224Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range224Table : List Erdos1011PriceWitness := [
  ⟨224, 32, 6, 6, 18⟩,
  ⟨224, 64, 6, 6, 18⟩,
  ⟨224, 96, 6, 8, 28⟩,
  ⟨224, 128, 6, 6, 18⟩,
  ⟨224, 160, 6, 8, 28⟩,
  ⟨224, 192, 6, 8, 28⟩,
  ⟨224, 224, 0, 10, 30⟩,
  ⟨225, 1, 6, 4, 22⟩,
  ⟨225, 32, 6, 6, 24⟩,
  ⟨225, 33, 6, 6, 36⟩,
  ⟨225, 64, 6, 6, 24⟩,
  ⟨225, 65, 6, 6, 36⟩,
  ⟨225, 96, 4, 8, 38⟩,
  ⟨225, 97, 4, 8, 42⟩,
  ⟨225, 128, 6, 6, 24⟩,
  ⟨225, 129, 6, 6, 36⟩,
  ⟨225, 160, 4, 8, 38⟩,
  ⟨225, 161, 4, 8, 42⟩,
  ⟨225, 192, 4, 8, 38⟩,
  ⟨225, 193, 4, 8, 42⟩,
  ⟨225, 224, 0, 10, 40⟩,
  ⟨225, 225, 0, 10, 40⟩,
  ⟨226, 2, 6, 4, 22⟩,
  ⟨226, 32, 6, 6, 24⟩,
  ⟨226, 34, 6, 6, 36⟩,
  ⟨226, 64, 6, 6, 24⟩,
  ⟨226, 66, 6, 6, 36⟩,
  ⟨226, 96, 4, 8, 38⟩,
  ⟨226, 98, 4, 8, 42⟩,
  ⟨226, 128, 6, 6, 24⟩,
  ⟨226, 130, 6, 6, 36⟩,
  ⟨226, 160, 4, 8, 38⟩,
  ⟨226, 162, 4, 8, 42⟩,
  ⟨226, 192, 4, 8, 38⟩,
  ⟨226, 194, 4, 8, 42⟩,
  ⟨226, 224, 0, 10, 40⟩,
  ⟨226, 226, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range224Keys : erdos1011PriceN41FreshS8L5Range224Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range224Domain 224 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range224Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range224Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range224 {R J : Nat}
    (hR : 224 ≤ R ∧ R < 227) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range224Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range224Keys erdos1011PriceN41FreshS8L5Range224Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range224

end ProofLab.Erdos1011N41
