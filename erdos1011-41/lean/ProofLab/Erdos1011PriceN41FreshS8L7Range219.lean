import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range219Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range219Table : List Erdos1011PriceWitness := [
  ⟨219, 1, 4, 4, 28⟩,
  ⟨219, 2, 4, 2, 28⟩,
  ⟨219, 8, 4, 2, 28⟩,
  ⟨219, 9, 3, 5, 44⟩,
  ⟨219, 10, 4, 4, 46⟩,
  ⟨219, 16, 4, 2, 28⟩,
  ⟨219, 17, 3, 5, 44⟩,
  ⟨219, 18, 4, 4, 44⟩,
  ⟨219, 64, 4, 2, 28⟩,
  ⟨219, 66, 4, 4, 44⟩,
  ⟨219, 72, 4, 4, 44⟩,
  ⟨219, 74, 4, 4, 56⟩,
  ⟨219, 80, 4, 4, 46⟩,
  ⟨219, 82, 4, 4, 56⟩,
  ⟨219, 128, 4, 4, 28⟩,
  ⟨219, 129, 2, 6, 42⟩,
  ⟨219, 130, 3, 5, 44⟩,
  ⟨219, 136, 3, 5, 44⟩,
  ⟨219, 137, 2, 6, 48⟩,
  ⟨219, 138, 2, 6, 54⟩,
  ⟨219, 144, 3, 5, 44⟩,
  ⟨219, 145, 2, 6, 48⟩,
  ⟨219, 146, 2, 6, 50⟩,
  ⟨219, 192, 3, 5, 44⟩,
  ⟨219, 194, 2, 6, 52⟩,
  ⟨219, 200, 2, 6, 50⟩,
  ⟨219, 202, 2, 6, 56⟩,
  ⟨219, 208, 2, 6, 54⟩,
  ⟨219, 210, 2, 6, 56⟩]

theorem erdos1011PriceN41FreshS8L7Range219Keys : erdos1011PriceN41FreshS8L7Range219Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range219Domain 219 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range219Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range219Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range219 {R J : Nat}
    (hR : 219 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range219Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range219Keys erdos1011PriceN41FreshS8L7Range219Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range219

end ProofLab.Erdos1011N41
