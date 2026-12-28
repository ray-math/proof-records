import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range169Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range169Table : List Erdos1011PriceWitness := [
  ⟨169, 1, 8, 4, 30⟩,
  ⟨169, 8, 8, 4, 30⟩,
  ⟨169, 9, 6, 6, 44⟩,
  ⟨169, 32, 6, 8, 30⟩,
  ⟨169, 33, 6, 8, 44⟩,
  ⟨169, 40, 6, 8, 44⟩,
  ⟨169, 41, 6, 8, 46⟩,
  ⟨169, 128, 6, 8, 30⟩,
  ⟨169, 129, 6, 8, 44⟩,
  ⟨169, 136, 6, 8, 44⟩,
  ⟨169, 137, 6, 8, 46⟩,
  ⟨169, 160, 4, 8, 40⟩,
  ⟨169, 161, 2, 8, 44⟩,
  ⟨169, 168, 2, 8, 44⟩,
  ⟨169, 169, 0, 10, 40⟩,
  ⟨170, 2, 8, 4, 30⟩,
  ⟨170, 8, 8, 4, 30⟩,
  ⟨170, 10, 6, 6, 44⟩,
  ⟨170, 32, 6, 8, 30⟩,
  ⟨170, 34, 6, 8, 44⟩,
  ⟨170, 40, 6, 8, 44⟩,
  ⟨170, 42, 6, 8, 46⟩,
  ⟨170, 128, 6, 8, 30⟩,
  ⟨170, 130, 6, 8, 44⟩,
  ⟨170, 136, 6, 8, 44⟩,
  ⟨170, 138, 6, 8, 46⟩,
  ⟨170, 160, 4, 8, 40⟩,
  ⟨170, 162, 2, 8, 44⟩,
  ⟨170, 168, 2, 8, 44⟩,
  ⟨170, 170, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range169Keys : erdos1011PriceN41FreshS8L5Range169Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range169Domain 169 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range169Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range169Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range169 {R J : Nat}
    (hR : 169 ≤ R ∧ R < 171) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range169Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range169Keys erdos1011PriceN41FreshS8L5Range169Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range169

end ProofLab.Erdos1011N41
