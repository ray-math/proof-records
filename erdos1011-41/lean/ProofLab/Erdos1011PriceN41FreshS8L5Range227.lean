import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range227Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range227Table : List Erdos1011PriceWitness := [
  ⟨227, 1, 4, 4, 26⟩,
  ⟨227, 2, 4, 4, 26⟩,
  ⟨227, 32, 4, 4, 26⟩,
  ⟨227, 33, 4, 6, 40⟩,
  ⟨227, 34, 4, 6, 40⟩,
  ⟨227, 64, 4, 4, 26⟩,
  ⟨227, 65, 4, 6, 40⟩,
  ⟨227, 66, 4, 6, 40⟩,
  ⟨227, 96, 4, 6, 40⟩,
  ⟨227, 97, 3, 7, 50⟩,
  ⟨227, 98, 3, 7, 50⟩,
  ⟨227, 128, 4, 4, 26⟩,
  ⟨227, 129, 4, 6, 40⟩,
  ⟨227, 130, 4, 6, 40⟩,
  ⟨227, 160, 4, 6, 40⟩,
  ⟨227, 161, 3, 7, 50⟩,
  ⟨227, 162, 3, 7, 50⟩,
  ⟨227, 192, 4, 6, 40⟩,
  ⟨227, 193, 3, 7, 50⟩,
  ⟨227, 194, 3, 7, 50⟩,
  ⟨227, 224, 2, 8, 46⟩,
  ⟨227, 225, 0, 10, 50⟩,
  ⟨227, 226, 0, 10, 50⟩,
  ⟨228, 4, 6, 4, 22⟩,
  ⟨228, 32, 6, 6, 24⟩,
  ⟨228, 36, 6, 6, 36⟩,
  ⟨228, 64, 6, 6, 24⟩,
  ⟨228, 68, 6, 6, 36⟩,
  ⟨228, 96, 4, 8, 38⟩,
  ⟨228, 100, 4, 8, 42⟩,
  ⟨228, 128, 6, 6, 24⟩,
  ⟨228, 132, 6, 6, 36⟩,
  ⟨228, 160, 4, 8, 38⟩,
  ⟨228, 164, 4, 8, 42⟩,
  ⟨228, 192, 4, 8, 38⟩,
  ⟨228, 196, 4, 8, 42⟩,
  ⟨228, 224, 0, 10, 40⟩,
  ⟨228, 228, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range227Keys : erdos1011PriceN41FreshS8L5Range227Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range227Domain 227 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range227Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range227Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range227 {R J : Nat}
    (hR : 227 ≤ R ∧ R < 229) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range227Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range227Keys erdos1011PriceN41FreshS8L5Range227Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range227

end ProofLab.Erdos1011N41
