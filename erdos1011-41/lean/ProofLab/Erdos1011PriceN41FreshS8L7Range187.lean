import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range187Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range187Table : List Erdos1011PriceWitness := [
  ⟨187, 1, 4, 2, 28⟩,
  ⟨187, 2, 4, 2, 28⟩,
  ⟨187, 8, 4, 2, 28⟩,
  ⟨187, 9, 4, 4, 44⟩,
  ⟨187, 10, 4, 4, 46⟩,
  ⟨187, 16, 4, 4, 28⟩,
  ⟨187, 17, 3, 5, 44⟩,
  ⟨187, 18, 3, 5, 44⟩,
  ⟨187, 32, 4, 2, 28⟩,
  ⟨187, 33, 4, 4, 46⟩,
  ⟨187, 34, 4, 4, 44⟩,
  ⟨187, 40, 4, 4, 44⟩,
  ⟨187, 41, 4, 4, 56⟩,
  ⟨187, 42, 4, 4, 56⟩,
  ⟨187, 128, 4, 4, 28⟩,
  ⟨187, 129, 3, 5, 44⟩,
  ⟨187, 130, 3, 5, 44⟩,
  ⟨187, 136, 3, 5, 44⟩,
  ⟨187, 137, 2, 6, 50⟩,
  ⟨187, 138, 2, 6, 54⟩,
  ⟨187, 144, 2, 6, 42⟩,
  ⟨187, 145, 2, 6, 48⟩,
  ⟨187, 146, 2, 6, 48⟩,
  ⟨187, 160, 3, 5, 44⟩,
  ⟨187, 161, 2, 6, 54⟩,
  ⟨187, 162, 2, 6, 50⟩,
  ⟨187, 168, 2, 6, 52⟩,
  ⟨187, 169, 2, 6, 56⟩,
  ⟨187, 170, 2, 6, 56⟩]

theorem erdos1011PriceN41FreshS8L7Range187Keys : erdos1011PriceN41FreshS8L7Range187Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range187Domain 187 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range187Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range187Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range187 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 188) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range187Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range187Keys erdos1011PriceN41FreshS8L7Range187Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range187

end ProofLab.Erdos1011N41
