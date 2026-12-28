import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range113Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range113Table : List Erdos1011PriceWitness := [
  ⟨113, 1, 6, 6, 28⟩,
  ⟨113, 16, 6, 6, 28⟩,
  ⟨113, 32, 6, 6, 28⟩,
  ⟨113, 33, 6, 8, 42⟩,
  ⟨113, 48, 6, 8, 42⟩,
  ⟨113, 64, 6, 6, 28⟩,
  ⟨113, 65, 6, 8, 42⟩,
  ⟨113, 80, 6, 8, 42⟩,
  ⟨113, 96, 4, 8, 42⟩,
  ⟨113, 97, 4, 8, 46⟩,
  ⟨113, 112, 4, 8, 46⟩,
  ⟨114, 2, 8, 4, 30⟩,
  ⟨114, 16, 8, 4, 30⟩,
  ⟨114, 18, 6, 6, 44⟩,
  ⟨114, 32, 6, 8, 30⟩,
  ⟨114, 34, 6, 8, 44⟩,
  ⟨114, 48, 6, 8, 44⟩,
  ⟨114, 50, 6, 8, 46⟩,
  ⟨114, 64, 6, 8, 30⟩,
  ⟨114, 66, 6, 8, 44⟩,
  ⟨114, 80, 6, 8, 44⟩,
  ⟨114, 82, 6, 8, 46⟩,
  ⟨114, 96, 4, 8, 40⟩,
  ⟨114, 98, 2, 8, 44⟩,
  ⟨114, 112, 2, 8, 44⟩,
  ⟨114, 114, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range113Keys : erdos1011PriceN41FreshS8L5Range113Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range113Domain 113 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range113Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range113Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range113 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range113Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range113Keys erdos1011PriceN41FreshS8L5Range113Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range113

end ProofLab.Erdos1011N41
