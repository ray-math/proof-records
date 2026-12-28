import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range185Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range185Table : List Erdos1011PriceWitness := [
  ⟨185, 1, 6, 2, 28⟩,
  ⟨185, 8, 4, 4, 30⟩,
  ⟨185, 9, 4, 4, 42⟩,
  ⟨185, 16, 4, 6, 28⟩,
  ⟨185, 17, 4, 6, 42⟩,
  ⟨185, 32, 6, 4, 28⟩,
  ⟨185, 33, 4, 4, 44⟩,
  ⟨185, 40, 4, 4, 44⟩,
  ⟨185, 41, 4, 6, 50⟩,
  ⟨185, 128, 4, 6, 28⟩,
  ⟨185, 129, 4, 6, 42⟩,
  ⟨185, 136, 4, 6, 42⟩,
  ⟨185, 137, 4, 6, 48⟩,
  ⟨185, 144, 3, 6, 42⟩,
  ⟨185, 145, 3, 6, 49⟩,
  ⟨185, 160, 4, 6, 42⟩,
  ⟨185, 161, 4, 6, 50⟩,
  ⟨185, 168, 3, 6, 50⟩,
  ⟨185, 169, 4, 6, 52⟩,
  ⟨186, 2, 6, 2, 28⟩,
  ⟨186, 8, 6, 4, 28⟩,
  ⟨186, 10, 4, 4, 44⟩,
  ⟨186, 16, 4, 6, 28⟩,
  ⟨186, 18, 4, 6, 42⟩,
  ⟨186, 32, 4, 4, 30⟩,
  ⟨186, 34, 4, 4, 42⟩,
  ⟨186, 40, 4, 4, 44⟩,
  ⟨186, 42, 4, 6, 50⟩,
  ⟨186, 128, 4, 6, 28⟩,
  ⟨186, 130, 4, 6, 42⟩,
  ⟨186, 136, 4, 6, 42⟩,
  ⟨186, 138, 4, 6, 50⟩,
  ⟨186, 144, 3, 6, 42⟩,
  ⟨186, 146, 3, 6, 49⟩,
  ⟨186, 160, 4, 6, 42⟩,
  ⟨186, 162, 4, 6, 48⟩,
  ⟨186, 168, 3, 6, 50⟩,
  ⟨186, 170, 4, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range185Keys : erdos1011PriceN41FreshS8L7Range185Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range185Domain 185 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range185Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range185Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range185 {R J : Nat}
    (hR : 185 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range185Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range185Keys erdos1011PriceN41FreshS8L7Range185Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range185

end ProofLab.Erdos1011N41
