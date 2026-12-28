import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range84Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range84Table : List Erdos1011PriceWitness := [
  ⟨84, 4, 6, 6, 22⟩,
  ⟨84, 16, 6, 6, 22⟩,
  ⟨84, 20, 6, 6, 30⟩,
  ⟨84, 64, 6, 6, 22⟩,
  ⟨84, 68, 4, 6, 28⟩,
  ⟨84, 80, 6, 6, 30⟩,
  ⟨84, 84, 0, 8, 24⟩,
  ⟨85, 1, 6, 6, 28⟩,
  ⟨85, 4, 6, 4, 28⟩,
  ⟨85, 5, 6, 6, 42⟩,
  ⟨85, 16, 6, 4, 28⟩,
  ⟨85, 17, 6, 6, 40⟩,
  ⟨85, 20, 6, 6, 40⟩,
  ⟨85, 21, 6, 6, 44⟩,
  ⟨85, 64, 6, 6, 28⟩,
  ⟨85, 68, 6, 6, 40⟩,
  ⟨85, 80, 6, 6, 42⟩,
  ⟨85, 84, 6, 6, 44⟩,
  ⟨86, 2, 6, 6, 28⟩,
  ⟨86, 4, 6, 6, 28⟩,
  ⟨86, 16, 6, 4, 28⟩,
  ⟨86, 18, 6, 6, 40⟩,
  ⟨86, 20, 6, 6, 42⟩,
  ⟨86, 64, 6, 4, 28⟩,
  ⟨86, 66, 6, 6, 42⟩,
  ⟨86, 68, 6, 6, 40⟩,
  ⟨86, 80, 6, 6, 40⟩,
  ⟨86, 82, 6, 6, 44⟩,
  ⟨86, 84, 6, 6, 44⟩]

theorem erdos1011PriceN41FreshS8L7Range84Keys : erdos1011PriceN41FreshS8L7Range84Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range84Domain 84 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range84Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range84Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range84 {R J : Nat}
    (hR : 84 ≤ R ∧ R < 87) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range84Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range84Keys erdos1011PriceN41FreshS8L7Range84Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range84

end ProofLab.Erdos1011N41
