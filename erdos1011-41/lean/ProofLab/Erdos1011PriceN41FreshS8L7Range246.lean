import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range246Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range246Table : List Erdos1011PriceWitness := [
  ⟨246, 2, 4, 2, 28⟩,
  ⟨246, 4, 4, 2, 28⟩,
  ⟨246, 16, 4, 2, 28⟩,
  ⟨246, 18, 4, 4, 44⟩,
  ⟨246, 20, 4, 4, 46⟩,
  ⟨246, 32, 4, 4, 28⟩,
  ⟨246, 34, 3, 5, 44⟩,
  ⟨246, 36, 3, 5, 44⟩,
  ⟨246, 64, 4, 2, 28⟩,
  ⟨246, 66, 4, 4, 46⟩,
  ⟨246, 68, 4, 4, 44⟩,
  ⟨246, 80, 4, 4, 44⟩,
  ⟨246, 82, 4, 4, 56⟩,
  ⟨246, 84, 4, 4, 56⟩,
  ⟨246, 128, 4, 4, 28⟩,
  ⟨246, 130, 3, 5, 44⟩,
  ⟨246, 132, 3, 5, 44⟩,
  ⟨246, 144, 3, 5, 44⟩,
  ⟨246, 146, 2, 6, 50⟩,
  ⟨246, 148, 2, 6, 54⟩,
  ⟨246, 160, 2, 6, 42⟩,
  ⟨246, 162, 2, 6, 48⟩,
  ⟨246, 164, 2, 6, 48⟩,
  ⟨246, 192, 3, 5, 44⟩,
  ⟨246, 194, 2, 6, 54⟩,
  ⟨246, 196, 2, 6, 50⟩,
  ⟨246, 208, 2, 6, 52⟩,
  ⟨246, 210, 2, 6, 56⟩,
  ⟨246, 212, 2, 6, 56⟩]

theorem erdos1011PriceN41FreshS8L7Range246Keys : erdos1011PriceN41FreshS8L7Range246Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range246Domain 246 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range246Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range246Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range246 {R J : Nat}
    (hR : 246 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range246Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range246Keys erdos1011PriceN41FreshS8L7Range246Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range246

end ProofLab.Erdos1011N41
