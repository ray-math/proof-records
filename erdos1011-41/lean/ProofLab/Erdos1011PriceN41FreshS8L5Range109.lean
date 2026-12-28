import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range109Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 6, 2, 32⟩,
  ⟨109, 4, 6, 4, 34⟩,
  ⟨109, 5, 6, 4, 52⟩,
  ⟨109, 8, 6, 4, 34⟩,
  ⟨109, 9, 6, 4, 52⟩,
  ⟨109, 32, 6, 6, 34⟩,
  ⟨109, 33, 4, 6, 52⟩,
  ⟨109, 36, 4, 6, 52⟩,
  ⟨109, 37, 4, 6, 60⟩,
  ⟨109, 40, 4, 6, 52⟩,
  ⟨109, 41, 4, 6, 60⟩,
  ⟨109, 64, 6, 6, 34⟩,
  ⟨109, 65, 4, 6, 52⟩,
  ⟨109, 68, 4, 6, 52⟩,
  ⟨109, 69, 4, 6, 60⟩,
  ⟨109, 72, 4, 6, 52⟩,
  ⟨109, 73, 4, 6, 60⟩,
  ⟨109, 96, 4, 8, 46⟩,
  ⟨109, 97, 2, 8, 54⟩,
  ⟨109, 100, 2, 8, 52⟩,
  ⟨109, 101, 2, 8, 54⟩,
  ⟨109, 104, 2, 8, 52⟩,
  ⟨109, 105, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range109Keys : erdos1011PriceN41FreshS8L5Range109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range109Domain 109 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range109Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 110) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range109Keys erdos1011PriceN41FreshS8L5Range109Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range109

end ProofLab.Erdos1011N41
