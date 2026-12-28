import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range142Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range142Table : List Erdos1011PriceWitness := [
  ⟨142, 2, 6, 4, 24⟩,
  ⟨142, 4, 6, 6, 24⟩,
  ⟨142, 8, 6, 4, 24⟩,
  ⟨142, 10, 6, 6, 36⟩,
  ⟨142, 128, 6, 6, 24⟩,
  ⟨142, 130, 4, 6, 38⟩,
  ⟨142, 132, 4, 8, 36⟩,
  ⟨142, 136, 4, 6, 38⟩,
  ⟨142, 138, 4, 8, 42⟩,
  ⟨143, 1, 4, 4, 26⟩,
  ⟨143, 2, 4, 4, 26⟩,
  ⟨143, 4, 4, 4, 26⟩,
  ⟨143, 5, 4, 6, 40⟩,
  ⟨143, 8, 4, 4, 26⟩,
  ⟨143, 9, 4, 4, 40⟩,
  ⟨143, 10, 4, 6, 40⟩,
  ⟨143, 128, 4, 4, 26⟩,
  ⟨143, 129, 4, 6, 40⟩,
  ⟨143, 130, 4, 6, 40⟩,
  ⟨143, 132, 4, 6, 40⟩,
  ⟨143, 133, 3, 6, 50⟩,
  ⟨143, 136, 4, 6, 40⟩,
  ⟨143, 137, 4, 6, 48⟩,
  ⟨143, 138, 3, 6, 50⟩,
  ⟨144, 16, 8, 6, 14⟩,
  ⟨144, 128, 6, 8, 14⟩,
  ⟨144, 144, 0, 8, 16⟩,
  ⟨145, 1, 6, 6, 22⟩,
  ⟨145, 16, 6, 6, 22⟩,
  ⟨145, 17, 6, 6, 28⟩,
  ⟨145, 128, 6, 8, 20⟩,
  ⟨145, 129, 4, 8, 28⟩,
  ⟨145, 144, 4, 8, 28⟩,
  ⟨145, 145, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range142Keys : erdos1011PriceN41FreshS8L7Range142Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range142Domain 142 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range142Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range142Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range142 {R J : Nat}
    (hR : 142 ≤ R ∧ R < 146) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range142Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range142Keys erdos1011PriceN41FreshS8L7Range142Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range142

end ProofLab.Erdos1011N41
