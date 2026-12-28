import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range174Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range174Table : List Erdos1011PriceWitness := [
  ⟨174, 2, 4, 4, 30⟩,
  ⟨174, 4, 4, 6, 28⟩,
  ⟨174, 8, 6, 4, 28⟩,
  ⟨174, 10, 4, 4, 44⟩,
  ⟨174, 32, 6, 2, 28⟩,
  ⟨174, 34, 4, 4, 42⟩,
  ⟨174, 36, 4, 6, 42⟩,
  ⟨174, 40, 4, 4, 44⟩,
  ⟨174, 42, 4, 6, 50⟩,
  ⟨174, 128, 4, 6, 28⟩,
  ⟨174, 130, 4, 6, 42⟩,
  ⟨174, 132, 3, 6, 42⟩,
  ⟨174, 136, 4, 6, 42⟩,
  ⟨174, 138, 3, 6, 50⟩,
  ⟨174, 160, 4, 6, 42⟩,
  ⟨174, 162, 4, 6, 48⟩,
  ⟨174, 164, 3, 6, 49⟩,
  ⟨174, 168, 4, 6, 50⟩,
  ⟨174, 170, 4, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range174Keys : erdos1011PriceN41FreshS8L7Range174Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range174Domain 174 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range174Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range174Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range174 {R J : Nat}
    (hR : 174 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range174Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range174Keys erdos1011PriceN41FreshS8L7Range174Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range174

end ProofLab.Erdos1011N41
