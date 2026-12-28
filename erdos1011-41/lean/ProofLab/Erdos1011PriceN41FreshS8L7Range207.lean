import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range207Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range207Table : List Erdos1011PriceWitness := [
  ⟨207, 1, 4, 4, 24⟩,
  ⟨207, 2, 4, 4, 24⟩,
  ⟨207, 4, 4, 4, 24⟩,
  ⟨207, 5, 3, 5, 42⟩,
  ⟨207, 8, 4, 2, 24⟩,
  ⟨207, 9, 3, 4, 42⟩,
  ⟨207, 10, 3, 4, 42⟩,
  ⟨207, 64, 4, 2, 24⟩,
  ⟨207, 66, 3, 4, 42⟩,
  ⟨207, 68, 3, 4, 42⟩,
  ⟨207, 72, 3, 4, 40⟩,
  ⟨207, 74, 3, 5, 51⟩,
  ⟨207, 128, 4, 4, 24⟩,
  ⟨207, 129, 3, 5, 42⟩,
  ⟨207, 130, 3, 5, 42⟩,
  ⟨207, 132, 3, 5, 42⟩,
  ⟨207, 133, 2, 6, 52⟩,
  ⟨207, 136, 3, 5, 42⟩,
  ⟨207, 137, 2, 6, 52⟩,
  ⟨207, 138, 3, 6, 52⟩,
  ⟨207, 192, 3, 5, 42⟩,
  ⟨207, 194, 3, 6, 52⟩,
  ⟨207, 196, 2, 6, 52⟩,
  ⟨207, 200, 3, 5, 51⟩,
  ⟨207, 202, 2, 6, 58⟩,
  ⟨208, 16, 8, 4, 22⟩,
  ⟨208, 64, 8, 4, 22⟩,
  ⟨208, 80, 8, 6, 28⟩,
  ⟨208, 128, 4, 8, 20⟩,
  ⟨208, 144, 4, 8, 26⟩,
  ⟨208, 192, 4, 8, 26⟩,
  ⟨208, 208, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range207Keys : erdos1011PriceN41FreshS8L7Range207Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range207Domain 207 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range207Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range207Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range207 {R J : Nat}
    (hR : 207 ≤ R ∧ R < 209) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range207Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range207Keys erdos1011PriceN41FreshS8L7Range207Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range207

end ProofLab.Erdos1011N41
