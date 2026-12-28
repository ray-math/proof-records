import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range150Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range150Table : List Erdos1011PriceWitness := [
  ⟨150, 2, 6, 6, 26⟩,
  ⟨150, 4, 6, 4, 26⟩,
  ⟨150, 16, 6, 4, 24⟩,
  ⟨150, 18, 6, 6, 38⟩,
  ⟨150, 20, 6, 6, 38⟩,
  ⟨150, 128, 4, 6, 26⟩,
  ⟨150, 130, 4, 8, 34⟩,
  ⟨150, 132, 4, 6, 36⟩,
  ⟨150, 144, 4, 6, 36⟩,
  ⟨150, 146, 4, 8, 38⟩,
  ⟨150, 148, 4, 8, 40⟩,
  ⟨151, 1, 4, 4, 30⟩,
  ⟨151, 2, 4, 6, 28⟩,
  ⟨151, 4, 6, 4, 28⟩,
  ⟨151, 5, 4, 4, 44⟩,
  ⟨151, 16, 6, 2, 28⟩,
  ⟨151, 17, 4, 4, 42⟩,
  ⟨151, 18, 4, 6, 42⟩,
  ⟨151, 20, 4, 4, 44⟩,
  ⟨151, 21, 4, 6, 50⟩,
  ⟨151, 128, 4, 6, 28⟩,
  ⟨151, 129, 4, 6, 42⟩,
  ⟨151, 130, 3, 6, 42⟩,
  ⟨151, 132, 4, 6, 42⟩,
  ⟨151, 133, 3, 6, 50⟩,
  ⟨151, 144, 4, 6, 42⟩,
  ⟨151, 145, 4, 6, 48⟩,
  ⟨151, 146, 3, 6, 49⟩,
  ⟨151, 148, 4, 6, 50⟩,
  ⟨151, 149, 4, 6, 52⟩,
  ⟨152, 8, 6, 6, 20⟩,
  ⟨152, 16, 6, 6, 20⟩,
  ⟨152, 128, 6, 6, 20⟩,
  ⟨152, 136, 6, 8, 28⟩,
  ⟨152, 144, 6, 8, 28⟩]

theorem erdos1011PriceN41FreshS8L7Range150Keys : erdos1011PriceN41FreshS8L7Range150Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range150Domain 150 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range150Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range150Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range150 {R J : Nat}
    (hR : 150 ≤ R ∧ R < 153) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range150Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range150Keys erdos1011PriceN41FreshS8L7Range150Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range150

end ProofLab.Erdos1011N41
