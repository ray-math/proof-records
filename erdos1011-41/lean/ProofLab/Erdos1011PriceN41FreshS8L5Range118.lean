import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range118Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range118Table : List Erdos1011PriceWitness := [
  ⟨118, 2, 6, 4, 34⟩,
  ⟨118, 4, 6, 4, 34⟩,
  ⟨118, 16, 6, 2, 32⟩,
  ⟨118, 18, 6, 4, 52⟩,
  ⟨118, 20, 6, 4, 52⟩,
  ⟨118, 32, 6, 6, 34⟩,
  ⟨118, 34, 4, 6, 52⟩,
  ⟨118, 36, 4, 6, 52⟩,
  ⟨118, 48, 4, 6, 52⟩,
  ⟨118, 50, 4, 6, 60⟩,
  ⟨118, 52, 4, 6, 60⟩,
  ⟨118, 64, 6, 6, 34⟩,
  ⟨118, 66, 4, 6, 52⟩,
  ⟨118, 68, 4, 6, 52⟩,
  ⟨118, 80, 4, 6, 52⟩,
  ⟨118, 82, 4, 6, 60⟩,
  ⟨118, 84, 4, 6, 60⟩,
  ⟨118, 96, 4, 8, 46⟩,
  ⟨118, 98, 2, 8, 52⟩,
  ⟨118, 100, 2, 8, 52⟩,
  ⟨118, 112, 2, 8, 54⟩,
  ⟨118, 114, 2, 8, 54⟩,
  ⟨118, 116, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range118Keys : erdos1011PriceN41FreshS8L5Range118Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range118Domain 118 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range118Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range118Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range118 {R J : Nat}
    (hR : 118 ≤ R ∧ R < 119) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range118Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range118Keys erdos1011PriceN41FreshS8L5Range118Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range118

end ProofLab.Erdos1011N41
