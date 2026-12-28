import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range213Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range213Table : List Erdos1011PriceWitness := [
  ⟨213, 1, 6, 4, 34⟩,
  ⟨213, 4, 6, 2, 32⟩,
  ⟨213, 5, 6, 4, 52⟩,
  ⟨213, 16, 6, 4, 34⟩,
  ⟨213, 20, 6, 4, 52⟩,
  ⟨213, 64, 6, 6, 34⟩,
  ⟨213, 65, 4, 6, 52⟩,
  ⟨213, 68, 4, 6, 52⟩,
  ⟨213, 69, 4, 6, 60⟩,
  ⟨213, 80, 4, 6, 52⟩,
  ⟨213, 84, 4, 6, 60⟩,
  ⟨213, 128, 6, 6, 34⟩,
  ⟨213, 129, 4, 6, 52⟩,
  ⟨213, 132, 4, 6, 52⟩,
  ⟨213, 133, 4, 6, 60⟩,
  ⟨213, 144, 4, 6, 52⟩,
  ⟨213, 148, 4, 6, 60⟩,
  ⟨213, 192, 4, 8, 46⟩,
  ⟨213, 193, 2, 8, 52⟩,
  ⟨213, 196, 2, 8, 54⟩,
  ⟨213, 197, 2, 8, 54⟩,
  ⟨213, 208, 2, 8, 52⟩,
  ⟨213, 212, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range213Keys : erdos1011PriceN41FreshS8L5Range213Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range213Domain 213 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range213Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range213Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range213 {R J : Nat}
    (hR : 213 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range213Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range213Keys erdos1011PriceN41FreshS8L5Range213Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range213

end ProofLab.Erdos1011N41
