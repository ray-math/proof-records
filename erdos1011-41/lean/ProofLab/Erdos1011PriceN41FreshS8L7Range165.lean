import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range165Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range165Table : List Erdos1011PriceWitness := [
  ⟨165, 1, 6, 4, 26⟩,
  ⟨165, 4, 6, 4, 28⟩,
  ⟨165, 5, 6, 4, 40⟩,
  ⟨165, 32, 6, 4, 28⟩,
  ⟨165, 33, 6, 4, 40⟩,
  ⟨165, 36, 6, 4, 40⟩,
  ⟨165, 37, 6, 6, 40⟩,
  ⟨165, 128, 4, 8, 24⟩,
  ⟨165, 129, 4, 6, 36⟩,
  ⟨165, 132, 4, 8, 34⟩,
  ⟨165, 133, 2, 8, 38⟩,
  ⟨165, 160, 4, 8, 34⟩,
  ⟨165, 161, 2, 8, 38⟩,
  ⟨165, 164, 0, 8, 34⟩,
  ⟨165, 165, 0, 8, 32⟩,
  ⟨166, 2, 6, 6, 24⟩,
  ⟨166, 4, 6, 6, 24⟩,
  ⟨166, 32, 6, 4, 24⟩,
  ⟨166, 34, 6, 6, 36⟩,
  ⟨166, 36, 6, 6, 36⟩,
  ⟨166, 128, 6, 6, 24⟩,
  ⟨166, 130, 4, 6, 38⟩,
  ⟨166, 132, 4, 6, 38⟩,
  ⟨166, 160, 4, 6, 38⟩,
  ⟨166, 162, 4, 8, 40⟩,
  ⟨166, 164, 4, 8, 40⟩]

theorem erdos1011PriceN41FreshS8L7Range165Keys : erdos1011PriceN41FreshS8L7Range165Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range165Domain 165 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range165Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range165Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range165 {R J : Nat}
    (hR : 165 ≤ R ∧ R < 167) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range165Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range165Keys erdos1011PriceN41FreshS8L7Range165Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range165

end ProofLab.Erdos1011N41
