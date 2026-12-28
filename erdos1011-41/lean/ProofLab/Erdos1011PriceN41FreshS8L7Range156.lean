import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range156Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range156Table : List Erdos1011PriceWitness := [
  ⟨156, 4, 6, 4, 24⟩,
  ⟨156, 8, 6, 6, 24⟩,
  ⟨156, 16, 6, 4, 24⟩,
  ⟨156, 20, 6, 6, 36⟩,
  ⟨156, 128, 6, 6, 24⟩,
  ⟨156, 132, 4, 6, 38⟩,
  ⟨156, 136, 4, 8, 36⟩,
  ⟨156, 144, 4, 6, 38⟩,
  ⟨156, 148, 4, 8, 42⟩,
  ⟨157, 1, 6, 2, 28⟩,
  ⟨157, 4, 6, 4, 28⟩,
  ⟨157, 5, 4, 4, 44⟩,
  ⟨157, 8, 4, 6, 28⟩,
  ⟨157, 9, 4, 6, 42⟩,
  ⟨157, 16, 4, 4, 30⟩,
  ⟨157, 17, 4, 4, 42⟩,
  ⟨157, 20, 4, 4, 44⟩,
  ⟨157, 21, 4, 6, 50⟩,
  ⟨157, 128, 4, 6, 28⟩,
  ⟨157, 129, 4, 6, 42⟩,
  ⟨157, 132, 4, 6, 42⟩,
  ⟨157, 133, 4, 6, 50⟩,
  ⟨157, 136, 3, 6, 42⟩,
  ⟨157, 137, 3, 6, 49⟩,
  ⟨157, 144, 4, 6, 42⟩,
  ⟨157, 145, 4, 6, 48⟩,
  ⟨157, 148, 3, 6, 50⟩,
  ⟨157, 149, 4, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range156Keys : erdos1011PriceN41FreshS8L7Range156Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range156Domain 156 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range156Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range156Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range156 {R J : Nat}
    (hR : 156 ≤ R ∧ R < 158) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range156Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range156Keys erdos1011PriceN41FreshS8L7Range156Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range156

end ProofLab.Erdos1011N41
