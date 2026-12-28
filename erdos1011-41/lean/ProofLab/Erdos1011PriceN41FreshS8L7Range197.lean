import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range197Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 6, 4, 26⟩,
  ⟨197, 4, 6, 4, 24⟩,
  ⟨197, 5, 6, 6, 38⟩,
  ⟨197, 64, 6, 6, 26⟩,
  ⟨197, 68, 6, 6, 38⟩,
  ⟨197, 128, 4, 6, 26⟩,
  ⟨197, 129, 4, 6, 36⟩,
  ⟨197, 132, 4, 6, 36⟩,
  ⟨197, 133, 4, 8, 40⟩,
  ⟨197, 192, 4, 8, 34⟩,
  ⟨197, 196, 4, 8, 38⟩,
  ⟨198, 2, 6, 4, 26⟩,
  ⟨198, 4, 6, 6, 26⟩,
  ⟨198, 64, 6, 4, 24⟩,
  ⟨198, 66, 6, 6, 38⟩,
  ⟨198, 68, 6, 6, 38⟩,
  ⟨198, 128, 4, 6, 26⟩,
  ⟨198, 130, 4, 6, 36⟩,
  ⟨198, 132, 4, 8, 34⟩,
  ⟨198, 192, 4, 6, 36⟩,
  ⟨198, 194, 4, 8, 40⟩,
  ⟨198, 196, 4, 8, 38⟩,
  ⟨199, 1, 4, 4, 26⟩,
  ⟨199, 2, 4, 4, 26⟩,
  ⟨199, 4, 4, 4, 26⟩,
  ⟨199, 5, 4, 6, 40⟩,
  ⟨199, 64, 4, 4, 26⟩,
  ⟨199, 66, 4, 6, 40⟩,
  ⟨199, 68, 4, 4, 40⟩,
  ⟨199, 128, 4, 4, 26⟩,
  ⟨199, 129, 4, 6, 40⟩,
  ⟨199, 130, 4, 6, 40⟩,
  ⟨199, 132, 4, 6, 40⟩,
  ⟨199, 133, 3, 6, 50⟩,
  ⟨199, 192, 4, 6, 40⟩,
  ⟨199, 194, 3, 6, 50⟩,
  ⟨199, 196, 4, 6, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range197Keys : erdos1011PriceN41FreshS8L7Range197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range197Domain 197 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range197Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 200) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range197Keys erdos1011PriceN41FreshS8L7Range197Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range197

end ProofLab.Erdos1011N41
