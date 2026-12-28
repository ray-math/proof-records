import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range171Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 6, 4, 34⟩,
  ⟨171, 2, 6, 4, 34⟩,
  ⟨171, 8, 6, 2, 32⟩,
  ⟨171, 9, 6, 4, 52⟩,
  ⟨171, 10, 6, 4, 52⟩,
  ⟨171, 32, 6, 6, 34⟩,
  ⟨171, 33, 4, 6, 52⟩,
  ⟨171, 34, 4, 6, 52⟩,
  ⟨171, 40, 4, 6, 52⟩,
  ⟨171, 41, 4, 6, 60⟩,
  ⟨171, 42, 4, 6, 60⟩,
  ⟨171, 128, 6, 6, 34⟩,
  ⟨171, 129, 4, 6, 52⟩,
  ⟨171, 130, 4, 6, 52⟩,
  ⟨171, 136, 4, 6, 52⟩,
  ⟨171, 137, 4, 6, 60⟩,
  ⟨171, 138, 4, 6, 60⟩,
  ⟨171, 160, 4, 8, 46⟩,
  ⟨171, 161, 2, 8, 52⟩,
  ⟨171, 162, 2, 8, 52⟩,
  ⟨171, 168, 2, 8, 54⟩,
  ⟨171, 169, 2, 8, 54⟩,
  ⟨171, 170, 2, 8, 54⟩,
  ⟨172, 4, 6, 6, 28⟩,
  ⟨172, 8, 6, 6, 28⟩,
  ⟨172, 32, 6, 6, 28⟩,
  ⟨172, 36, 6, 8, 42⟩,
  ⟨172, 40, 6, 8, 42⟩,
  ⟨172, 128, 6, 6, 28⟩,
  ⟨172, 132, 6, 8, 42⟩,
  ⟨172, 136, 6, 8, 42⟩,
  ⟨172, 160, 4, 8, 42⟩,
  ⟨172, 164, 4, 8, 46⟩,
  ⟨172, 168, 4, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L5Range171Keys : erdos1011PriceN41FreshS8L5Range171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range171Domain 171 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range171Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 173) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range171Keys erdos1011PriceN41FreshS8L5Range171Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range171

end ProofLab.Erdos1011N41
