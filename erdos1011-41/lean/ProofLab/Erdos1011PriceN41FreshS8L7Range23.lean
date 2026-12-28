import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range23Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range23Table : List Erdos1011PriceWitness := [
  ⟨23, 1, 6, 6, 30⟩,
  ⟨23, 2, 6, 8, 28⟩,
  ⟨23, 4, 6, 6, 30⟩,
  ⟨23, 5, 6, 6, 44⟩,
  ⟨23, 16, 6, 4, 30⟩,
  ⟨23, 17, 6, 6, 42⟩,
  ⟨23, 18, 6, 8, 42⟩,
  ⟨23, 20, 6, 6, 44⟩,
  ⟨23, 21, 6, 8, 46⟩,
  ⟨24, 8, 8, 8, 16⟩,
  ⟨24, 16, 8, 8, 16⟩,
  ⟨25, 1, 8, 6, 24⟩,
  ⟨25, 8, 8, 8, 24⟩,
  ⟨25, 9, 6, 8, 32⟩,
  ⟨25, 16, 8, 8, 24⟩,
  ⟨25, 17, 6, 8, 32⟩,
  ⟨26, 2, 8, 6, 22⟩,
  ⟨26, 8, 6, 6, 24⟩,
  ⟨26, 10, 6, 8, 32⟩,
  ⟨26, 16, 6, 8, 22⟩,
  ⟨26, 18, 6, 8, 30⟩,
  ⟨27, 1, 6, 6, 28⟩,
  ⟨27, 2, 6, 6, 28⟩,
  ⟨27, 8, 6, 6, 28⟩,
  ⟨27, 9, 6, 6, 42⟩,
  ⟨27, 10, 6, 6, 44⟩,
  ⟨27, 16, 6, 6, 28⟩,
  ⟨27, 17, 4, 8, 40⟩,
  ⟨27, 18, 6, 6, 42⟩,
  ⟨28, 4, 8, 6, 24⟩,
  ⟨28, 8, 6, 8, 24⟩,
  ⟨28, 16, 8, 6, 24⟩,
  ⟨28, 20, 8, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range23Keys : erdos1011PriceN41FreshS8L7Range23Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range23Domain 23 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range23Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range23Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range23 {R J : Nat}
    (hR : 23 ≤ R ∧ R < 29) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range23Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range23Keys erdos1011PriceN41FreshS8L7Range23Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range23

end ProofLab.Erdos1011N41
