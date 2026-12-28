import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range101Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range101Table : List Erdos1011PriceWitness := [
  ⟨101, 1, 8, 4, 30⟩,
  ⟨101, 4, 8, 4, 30⟩,
  ⟨101, 5, 6, 6, 44⟩,
  ⟨101, 32, 6, 8, 30⟩,
  ⟨101, 33, 6, 8, 44⟩,
  ⟨101, 36, 6, 8, 44⟩,
  ⟨101, 37, 6, 8, 46⟩,
  ⟨101, 64, 6, 8, 30⟩,
  ⟨101, 65, 6, 8, 44⟩,
  ⟨101, 68, 6, 8, 44⟩,
  ⟨101, 69, 6, 8, 46⟩,
  ⟨101, 96, 4, 8, 40⟩,
  ⟨101, 97, 2, 8, 44⟩,
  ⟨101, 100, 2, 8, 44⟩,
  ⟨101, 101, 0, 10, 40⟩,
  ⟨102, 2, 6, 6, 28⟩,
  ⟨102, 4, 6, 6, 28⟩,
  ⟨102, 32, 6, 6, 28⟩,
  ⟨102, 34, 6, 8, 42⟩,
  ⟨102, 36, 6, 8, 42⟩,
  ⟨102, 64, 6, 6, 28⟩,
  ⟨102, 66, 6, 8, 42⟩,
  ⟨102, 68, 6, 8, 42⟩,
  ⟨102, 96, 4, 8, 42⟩,
  ⟨102, 98, 4, 8, 46⟩,
  ⟨102, 100, 4, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L5Range101Keys : erdos1011PriceN41FreshS8L5Range101Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range101Domain 101 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range101Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range101Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range101 {R J : Nat}
    (hR : 101 ≤ R ∧ R < 103) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range101Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range101Keys erdos1011PriceN41FreshS8L5Range101Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range101

end ProofLab.Erdos1011N41
