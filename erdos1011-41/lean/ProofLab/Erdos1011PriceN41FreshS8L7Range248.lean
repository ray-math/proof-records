import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range248Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range248Table : List Erdos1011PriceWitness := [
  ⟨248, 8, 4, 4, 26⟩,
  ⟨248, 16, 4, 4, 26⟩,
  ⟨248, 32, 4, 4, 26⟩,
  ⟨248, 40, 4, 6, 40⟩,
  ⟨248, 64, 4, 4, 26⟩,
  ⟨248, 72, 4, 4, 40⟩,
  ⟨248, 80, 4, 6, 40⟩,
  ⟨248, 128, 4, 4, 26⟩,
  ⟨248, 136, 4, 6, 40⟩,
  ⟨248, 144, 4, 6, 40⟩,
  ⟨248, 160, 4, 6, 40⟩,
  ⟨248, 168, 3, 6, 50⟩,
  ⟨248, 192, 4, 6, 40⟩,
  ⟨248, 200, 4, 6, 48⟩,
  ⟨248, 208, 3, 6, 50⟩,
  ⟨249, 1, 4, 2, 24⟩,
  ⟨249, 8, 4, 2, 24⟩,
  ⟨249, 9, 3, 4, 40⟩,
  ⟨249, 16, 4, 4, 24⟩,
  ⟨249, 17, 3, 4, 42⟩,
  ⟨249, 32, 4, 4, 24⟩,
  ⟨249, 33, 3, 4, 42⟩,
  ⟨249, 40, 3, 4, 42⟩,
  ⟨249, 41, 3, 5, 51⟩,
  ⟨249, 64, 4, 4, 24⟩,
  ⟨249, 72, 3, 4, 42⟩,
  ⟨249, 80, 3, 5, 42⟩,
  ⟨249, 128, 4, 4, 24⟩,
  ⟨249, 129, 3, 5, 42⟩,
  ⟨249, 136, 3, 5, 42⟩,
  ⟨249, 137, 3, 5, 51⟩,
  ⟨249, 144, 3, 5, 42⟩,
  ⟨249, 145, 2, 6, 52⟩,
  ⟨249, 160, 3, 5, 42⟩,
  ⟨249, 161, 3, 6, 52⟩,
  ⟨249, 168, 3, 6, 52⟩,
  ⟨249, 169, 2, 6, 58⟩,
  ⟨249, 192, 3, 5, 42⟩,
  ⟨249, 200, 2, 6, 52⟩,
  ⟨249, 208, 2, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range248Keys : erdos1011PriceN41FreshS8L7Range248Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range248Domain 248 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range248Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range248Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range248 {R J : Nat}
    (hR : 248 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range248Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range248Keys erdos1011PriceN41FreshS8L7Range248Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range248

end ProofLab.Erdos1011N41
