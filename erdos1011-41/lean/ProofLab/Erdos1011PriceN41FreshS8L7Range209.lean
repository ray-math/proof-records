import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range209Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range209Table : List Erdos1011PriceWitness := [
  ⟨209, 1, 6, 6, 26⟩,
  ⟨209, 16, 6, 4, 24⟩,
  ⟨209, 17, 6, 6, 38⟩,
  ⟨209, 64, 6, 4, 26⟩,
  ⟨209, 80, 6, 6, 38⟩,
  ⟨209, 128, 4, 6, 26⟩,
  ⟨209, 129, 4, 8, 34⟩,
  ⟨209, 144, 4, 6, 36⟩,
  ⟨209, 145, 4, 8, 38⟩,
  ⟨209, 192, 4, 6, 36⟩,
  ⟨209, 208, 4, 8, 40⟩,
  ⟨210, 2, 6, 4, 28⟩,
  ⟨210, 16, 6, 4, 28⟩,
  ⟨210, 18, 6, 4, 40⟩,
  ⟨210, 64, 6, 4, 26⟩,
  ⟨210, 66, 6, 4, 40⟩,
  ⟨210, 80, 6, 4, 40⟩,
  ⟨210, 82, 6, 6, 40⟩,
  ⟨210, 128, 4, 8, 24⟩,
  ⟨210, 130, 4, 8, 34⟩,
  ⟨210, 144, 4, 8, 34⟩,
  ⟨210, 146, 0, 8, 34⟩,
  ⟨210, 192, 4, 6, 36⟩,
  ⟨210, 194, 2, 8, 38⟩,
  ⟨210, 208, 2, 8, 38⟩,
  ⟨210, 210, 0, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range209Keys : erdos1011PriceN41FreshS8L7Range209Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range209Domain 209 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range209Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range209Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range209 {R J : Nat}
    (hR : 209 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range209Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range209Keys erdos1011PriceN41FreshS8L7Range209Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range209

end ProofLab.Erdos1011N41
