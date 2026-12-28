import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range228Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range228Table : List Erdos1011PriceWitness := [
  ⟨228, 4, 6, 4, 24⟩,
  ⟨228, 32, 6, 6, 24⟩,
  ⟨228, 36, 6, 6, 36⟩,
  ⟨228, 64, 6, 6, 24⟩,
  ⟨228, 68, 6, 6, 36⟩,
  ⟨228, 128, 6, 6, 24⟩,
  ⟨228, 132, 4, 6, 38⟩,
  ⟨228, 160, 4, 6, 38⟩,
  ⟨228, 164, 4, 8, 40⟩,
  ⟨228, 192, 4, 6, 38⟩,
  ⟨228, 196, 4, 8, 40⟩,
  ⟨229, 1, 6, 4, 28⟩,
  ⟨229, 4, 6, 2, 28⟩,
  ⟨229, 5, 4, 4, 44⟩,
  ⟨229, 32, 4, 4, 30⟩,
  ⟨229, 33, 4, 4, 44⟩,
  ⟨229, 36, 4, 4, 42⟩,
  ⟨229, 37, 4, 6, 50⟩,
  ⟨229, 64, 4, 6, 28⟩,
  ⟨229, 68, 4, 6, 42⟩,
  ⟨229, 128, 4, 6, 28⟩,
  ⟨229, 129, 4, 6, 42⟩,
  ⟨229, 132, 4, 6, 42⟩,
  ⟨229, 133, 4, 6, 50⟩,
  ⟨229, 160, 4, 6, 42⟩,
  ⟨229, 161, 3, 6, 50⟩,
  ⟨229, 164, 4, 6, 48⟩,
  ⟨229, 165, 4, 6, 52⟩,
  ⟨229, 192, 3, 6, 42⟩,
  ⟨229, 196, 3, 6, 49⟩]

theorem erdos1011PriceN41FreshS8L7Range228Keys : erdos1011PriceN41FreshS8L7Range228Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range228Domain 228 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range228Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range228Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range228 {R J : Nat}
    (hR : 228 ≤ R ∧ R < 230) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range228Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range228Keys erdos1011PriceN41FreshS8L7Range228Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range228

end ProofLab.Erdos1011N41
