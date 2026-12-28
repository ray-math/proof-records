import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range177Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range177Table : List Erdos1011PriceWitness := [
  ⟨177, 1, 6, 6, 28⟩,
  ⟨177, 16, 6, 6, 28⟩,
  ⟨177, 32, 6, 6, 28⟩,
  ⟨177, 33, 6, 8, 42⟩,
  ⟨177, 48, 6, 8, 42⟩,
  ⟨177, 128, 6, 6, 28⟩,
  ⟨177, 129, 6, 8, 42⟩,
  ⟨177, 144, 6, 8, 42⟩,
  ⟨177, 160, 4, 8, 42⟩,
  ⟨177, 161, 4, 8, 46⟩,
  ⟨177, 176, 4, 8, 46⟩,
  ⟨178, 2, 8, 4, 30⟩,
  ⟨178, 16, 8, 4, 30⟩,
  ⟨178, 18, 6, 6, 44⟩,
  ⟨178, 32, 6, 8, 30⟩,
  ⟨178, 34, 6, 8, 44⟩,
  ⟨178, 48, 6, 8, 44⟩,
  ⟨178, 50, 6, 8, 46⟩,
  ⟨178, 128, 6, 8, 30⟩,
  ⟨178, 130, 6, 8, 44⟩,
  ⟨178, 144, 6, 8, 44⟩,
  ⟨178, 146, 6, 8, 46⟩,
  ⟨178, 160, 4, 8, 40⟩,
  ⟨178, 162, 2, 8, 44⟩,
  ⟨178, 176, 2, 8, 44⟩,
  ⟨178, 178, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range177Keys : erdos1011PriceN41FreshS8L5Range177Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range177Domain 177 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range177Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range177Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range177 {R J : Nat}
    (hR : 177 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range177Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range177Keys erdos1011PriceN41FreshS8L5Range177Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range177

end ProofLab.Erdos1011N41
