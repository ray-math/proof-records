import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range105Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range105Table : List Erdos1011PriceWitness := [
  ⟨105, 1, 8, 4, 30⟩,
  ⟨105, 8, 8, 4, 30⟩,
  ⟨105, 9, 6, 6, 44⟩,
  ⟨105, 32, 6, 8, 30⟩,
  ⟨105, 33, 6, 8, 44⟩,
  ⟨105, 40, 6, 8, 44⟩,
  ⟨105, 41, 6, 8, 46⟩,
  ⟨105, 64, 6, 8, 30⟩,
  ⟨105, 65, 6, 8, 44⟩,
  ⟨105, 72, 6, 8, 44⟩,
  ⟨105, 73, 6, 8, 46⟩,
  ⟨105, 96, 4, 8, 40⟩,
  ⟨105, 97, 2, 8, 44⟩,
  ⟨105, 104, 2, 8, 44⟩,
  ⟨105, 105, 0, 10, 40⟩,
  ⟨106, 2, 8, 4, 30⟩,
  ⟨106, 8, 8, 4, 30⟩,
  ⟨106, 10, 6, 6, 44⟩,
  ⟨106, 32, 6, 8, 30⟩,
  ⟨106, 34, 6, 8, 44⟩,
  ⟨106, 40, 6, 8, 44⟩,
  ⟨106, 42, 6, 8, 46⟩,
  ⟨106, 64, 6, 8, 30⟩,
  ⟨106, 66, 6, 8, 44⟩,
  ⟨106, 72, 6, 8, 44⟩,
  ⟨106, 74, 6, 8, 46⟩,
  ⟨106, 96, 4, 8, 40⟩,
  ⟨106, 98, 2, 8, 44⟩,
  ⟨106, 104, 2, 8, 44⟩,
  ⟨106, 106, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range105Keys : erdos1011PriceN41FreshS8L5Range105Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range105Domain 105 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range105Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range105Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range105 {R J : Nat}
    (hR : 105 ≤ R ∧ R < 107) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range105Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range105Keys erdos1011PriceN41FreshS8L5Range105Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range105

end ProofLab.Erdos1011N41
