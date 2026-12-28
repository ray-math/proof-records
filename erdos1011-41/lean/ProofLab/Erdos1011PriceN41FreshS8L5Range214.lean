import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range214Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 6, 4, 34⟩,
  ⟨214, 4, 6, 4, 34⟩,
  ⟨214, 16, 6, 2, 32⟩,
  ⟨214, 18, 6, 4, 52⟩,
  ⟨214, 20, 6, 4, 52⟩,
  ⟨214, 64, 6, 6, 34⟩,
  ⟨214, 66, 4, 6, 52⟩,
  ⟨214, 68, 4, 6, 52⟩,
  ⟨214, 80, 4, 6, 52⟩,
  ⟨214, 82, 4, 6, 60⟩,
  ⟨214, 84, 4, 6, 60⟩,
  ⟨214, 128, 6, 6, 34⟩,
  ⟨214, 130, 4, 6, 52⟩,
  ⟨214, 132, 4, 6, 52⟩,
  ⟨214, 144, 4, 6, 52⟩,
  ⟨214, 146, 4, 6, 60⟩,
  ⟨214, 148, 4, 6, 60⟩,
  ⟨214, 192, 4, 8, 46⟩,
  ⟨214, 194, 2, 8, 52⟩,
  ⟨214, 196, 2, 8, 52⟩,
  ⟨214, 208, 2, 8, 54⟩,
  ⟨214, 210, 2, 8, 54⟩,
  ⟨214, 212, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range214Keys : erdos1011PriceN41FreshS8L5Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range214Domain 214 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range214Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range214Keys erdos1011PriceN41FreshS8L5Range214Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range214

end ProofLab.Erdos1011N41
