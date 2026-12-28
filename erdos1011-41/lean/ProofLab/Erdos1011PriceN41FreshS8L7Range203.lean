import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range203Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range203Table : List Erdos1011PriceWitness := [
  ⟨203, 1, 4, 6, 28⟩,
  ⟨203, 2, 6, 4, 28⟩,
  ⟨203, 8, 6, 2, 28⟩,
  ⟨203, 9, 4, 6, 42⟩,
  ⟨203, 10, 4, 4, 44⟩,
  ⟨203, 64, 4, 4, 30⟩,
  ⟨203, 66, 4, 4, 44⟩,
  ⟨203, 72, 4, 4, 42⟩,
  ⟨203, 74, 4, 6, 50⟩,
  ⟨203, 128, 4, 6, 28⟩,
  ⟨203, 129, 3, 6, 42⟩,
  ⟨203, 130, 4, 6, 42⟩,
  ⟨203, 136, 4, 6, 42⟩,
  ⟨203, 137, 3, 6, 49⟩,
  ⟨203, 138, 4, 6, 50⟩,
  ⟨203, 192, 4, 6, 42⟩,
  ⟨203, 194, 3, 6, 50⟩,
  ⟨203, 200, 4, 6, 48⟩,
  ⟨203, 202, 4, 6, 52⟩,
  ⟨204, 4, 6, 6, 24⟩,
  ⟨204, 8, 6, 6, 24⟩,
  ⟨204, 64, 6, 4, 24⟩,
  ⟨204, 68, 6, 6, 36⟩,
  ⟨204, 72, 6, 6, 36⟩,
  ⟨204, 128, 6, 6, 24⟩,
  ⟨204, 132, 4, 6, 38⟩,
  ⟨204, 136, 4, 6, 38⟩,
  ⟨204, 192, 4, 6, 38⟩,
  ⟨204, 196, 4, 8, 40⟩,
  ⟨204, 200, 4, 8, 40⟩]

theorem erdos1011PriceN41FreshS8L7Range203Keys : erdos1011PriceN41FreshS8L7Range203Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range203Domain 203 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range203Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range203Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range203 {R J : Nat}
    (hR : 203 ≤ R ∧ R < 205) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range203Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range203Keys erdos1011PriceN41FreshS8L7Range203Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range203

end ProofLab.Erdos1011N41
