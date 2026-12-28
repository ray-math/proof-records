import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range220Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range220Table : List Erdos1011PriceWitness := [
  ⟨220, 4, 4, 4, 30⟩,
  ⟨220, 8, 4, 6, 28⟩,
  ⟨220, 16, 6, 4, 28⟩,
  ⟨220, 20, 4, 4, 44⟩,
  ⟨220, 64, 6, 2, 28⟩,
  ⟨220, 68, 4, 4, 42⟩,
  ⟨220, 72, 4, 6, 42⟩,
  ⟨220, 80, 4, 4, 44⟩,
  ⟨220, 84, 4, 6, 50⟩,
  ⟨220, 128, 4, 6, 28⟩,
  ⟨220, 132, 4, 6, 42⟩,
  ⟨220, 136, 3, 6, 42⟩,
  ⟨220, 144, 4, 6, 42⟩,
  ⟨220, 148, 3, 6, 50⟩,
  ⟨220, 192, 4, 6, 42⟩,
  ⟨220, 196, 4, 6, 48⟩,
  ⟨220, 200, 3, 6, 49⟩,
  ⟨220, 208, 4, 6, 50⟩,
  ⟨220, 212, 4, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range220Keys : erdos1011PriceN41FreshS8L7Range220Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range220Domain 220 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range220Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range220Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range220 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 221) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range220Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range220Keys erdos1011PriceN41FreshS8L7Range220Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range220

end ProofLab.Erdos1011N41
