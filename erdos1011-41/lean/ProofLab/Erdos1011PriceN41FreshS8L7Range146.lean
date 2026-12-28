import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range146Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 6, 6, 22⟩,
  ⟨146, 16, 6, 6, 22⟩,
  ⟨146, 18, 6, 6, 28⟩,
  ⟨146, 128, 6, 8, 20⟩,
  ⟨146, 130, 4, 8, 28⟩,
  ⟨146, 144, 4, 8, 28⟩,
  ⟨146, 146, 0, 8, 24⟩,
  ⟨147, 1, 6, 6, 24⟩,
  ⟨147, 2, 6, 6, 24⟩,
  ⟨147, 16, 6, 4, 24⟩,
  ⟨147, 17, 6, 6, 36⟩,
  ⟨147, 18, 6, 6, 36⟩,
  ⟨147, 128, 6, 6, 24⟩,
  ⟨147, 129, 4, 6, 38⟩,
  ⟨147, 130, 4, 6, 38⟩,
  ⟨147, 144, 4, 6, 38⟩,
  ⟨147, 145, 4, 8, 40⟩,
  ⟨147, 146, 4, 8, 40⟩,
  ⟨148, 4, 8, 4, 22⟩,
  ⟨148, 16, 8, 4, 22⟩,
  ⟨148, 20, 8, 6, 28⟩,
  ⟨148, 128, 4, 8, 20⟩,
  ⟨148, 132, 4, 8, 26⟩,
  ⟨148, 144, 4, 8, 26⟩,
  ⟨148, 148, 0, 8, 24⟩,
  ⟨149, 1, 6, 4, 28⟩,
  ⟨149, 4, 6, 4, 26⟩,
  ⟨149, 5, 6, 4, 40⟩,
  ⟨149, 16, 6, 4, 28⟩,
  ⟨149, 17, 6, 4, 40⟩,
  ⟨149, 20, 6, 4, 40⟩,
  ⟨149, 21, 6, 6, 40⟩,
  ⟨149, 128, 4, 8, 24⟩,
  ⟨149, 129, 4, 8, 34⟩,
  ⟨149, 132, 4, 6, 36⟩,
  ⟨149, 133, 2, 8, 38⟩,
  ⟨149, 144, 4, 8, 34⟩,
  ⟨149, 145, 0, 8, 34⟩,
  ⟨149, 148, 2, 8, 38⟩,
  ⟨149, 149, 0, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range146Keys : erdos1011PriceN41FreshS8L7Range146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range146Domain 146 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range146Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 150) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range146Keys erdos1011PriceN41FreshS8L7Range146Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range146

end ProofLab.Erdos1011N41
