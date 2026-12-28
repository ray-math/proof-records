import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range237Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range237Table : List Erdos1011PriceWitness := [
  ⟨237, 1, 4, 2, 28⟩,
  ⟨237, 4, 4, 2, 28⟩,
  ⟨237, 5, 4, 4, 46⟩,
  ⟨237, 8, 4, 2, 28⟩,
  ⟨237, 9, 4, 4, 44⟩,
  ⟨237, 32, 4, 2, 28⟩,
  ⟨237, 33, 4, 4, 44⟩,
  ⟨237, 36, 4, 4, 44⟩,
  ⟨237, 37, 4, 4, 56⟩,
  ⟨237, 40, 4, 4, 46⟩,
  ⟨237, 41, 4, 4, 56⟩,
  ⟨237, 64, 4, 4, 28⟩,
  ⟨237, 68, 3, 5, 44⟩,
  ⟨237, 72, 3, 5, 44⟩,
  ⟨237, 128, 4, 4, 28⟩,
  ⟨237, 129, 3, 5, 44⟩,
  ⟨237, 132, 3, 5, 44⟩,
  ⟨237, 133, 2, 6, 54⟩,
  ⟨237, 136, 3, 5, 44⟩,
  ⟨237, 137, 2, 6, 50⟩,
  ⟨237, 160, 3, 5, 44⟩,
  ⟨237, 161, 2, 6, 52⟩,
  ⟨237, 164, 2, 6, 50⟩,
  ⟨237, 165, 2, 6, 56⟩,
  ⟨237, 168, 2, 6, 54⟩,
  ⟨237, 169, 2, 6, 56⟩,
  ⟨237, 192, 2, 6, 42⟩,
  ⟨237, 196, 2, 6, 48⟩,
  ⟨237, 200, 2, 6, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range237Keys : erdos1011PriceN41FreshS8L7Range237Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range237Domain 237 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range237Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range237Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range237 {R J : Nat}
    (hR : 237 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range237Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range237Keys erdos1011PriceN41FreshS8L7Range237Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range237

end ProofLab.Erdos1011N41
