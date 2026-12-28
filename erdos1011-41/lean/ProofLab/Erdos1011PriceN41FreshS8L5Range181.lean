import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range181Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range181Table : List Erdos1011PriceWitness := [
  ⟨181, 1, 6, 4, 34⟩,
  ⟨181, 4, 6, 2, 32⟩,
  ⟨181, 5, 6, 4, 52⟩,
  ⟨181, 16, 6, 4, 34⟩,
  ⟨181, 20, 6, 4, 52⟩,
  ⟨181, 32, 6, 6, 34⟩,
  ⟨181, 33, 4, 6, 52⟩,
  ⟨181, 36, 4, 6, 52⟩,
  ⟨181, 37, 4, 6, 60⟩,
  ⟨181, 48, 4, 6, 52⟩,
  ⟨181, 52, 4, 6, 60⟩,
  ⟨181, 128, 6, 6, 34⟩,
  ⟨181, 129, 4, 6, 52⟩,
  ⟨181, 132, 4, 6, 52⟩,
  ⟨181, 133, 4, 6, 60⟩,
  ⟨181, 144, 4, 6, 52⟩,
  ⟨181, 148, 4, 6, 60⟩,
  ⟨181, 160, 4, 8, 46⟩,
  ⟨181, 161, 2, 8, 52⟩,
  ⟨181, 164, 2, 8, 54⟩,
  ⟨181, 165, 2, 8, 54⟩,
  ⟨181, 176, 2, 8, 52⟩,
  ⟨181, 180, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range181Keys : erdos1011PriceN41FreshS8L5Range181Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range181Domain 181 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range181Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range181Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range181 {R J : Nat}
    (hR : 181 ≤ R ∧ R < 182) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range181Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range181Keys erdos1011PriceN41FreshS8L5Range181Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range181

end ProofLab.Erdos1011N41
