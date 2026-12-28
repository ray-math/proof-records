import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range79Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range79Table : List Erdos1011PriceWitness := [
  ⟨79, 1, 6, 4, 36⟩,
  ⟨79, 2, 6, 6, 36⟩,
  ⟨79, 4, 6, 6, 36⟩,
  ⟨79, 5, 6, 6, 56⟩,
  ⟨79, 8, 6, 4, 36⟩,
  ⟨79, 9, 6, 6, 56⟩,
  ⟨79, 10, 6, 6, 56⟩,
  ⟨79, 64, 6, 6, 36⟩,
  ⟨79, 65, 6, 6, 56⟩,
  ⟨79, 66, 4, 8, 56⟩,
  ⟨79, 68, 4, 8, 56⟩,
  ⟨79, 69, 4, 8, 64⟩,
  ⟨79, 72, 6, 6, 56⟩,
  ⟨79, 73, 6, 8, 66⟩,
  ⟨79, 74, 4, 8, 64⟩,
  ⟨80, 16, 10, 8, 18⟩,
  ⟨80, 64, 8, 10, 18⟩,
  ⟨80, 80, 0, 10, 20⟩,
  ⟨81, 1, 8, 8, 26⟩,
  ⟨81, 16, 8, 8, 26⟩,
  ⟨81, 64, 8, 8, 26⟩,
  ⟨81, 65, 6, 10, 36⟩,
  ⟨81, 80, 6, 10, 36⟩,
  ⟨82, 2, 8, 6, 28⟩,
  ⟨82, 16, 8, 6, 28⟩,
  ⟨82, 18, 8, 8, 36⟩,
  ⟨82, 64, 6, 10, 26⟩,
  ⟨82, 66, 6, 10, 34⟩,
  ⟨82, 80, 6, 10, 34⟩,
  ⟨82, 82, 0, 10, 30⟩,
  ⟨83, 1, 8, 8, 32⟩,
  ⟨83, 2, 8, 6, 32⟩,
  ⟨83, 16, 8, 6, 32⟩,
  ⟨83, 18, 6, 8, 48⟩,
  ⟨83, 64, 8, 8, 32⟩,
  ⟨83, 65, 6, 8, 48⟩,
  ⟨83, 66, 6, 8, 48⟩,
  ⟨83, 80, 6, 8, 48⟩,
  ⟨83, 82, 6, 8, 52⟩]

theorem erdos1011PriceN41FreshS8L5Range79Keys : erdos1011PriceN41FreshS8L5Range79Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range79Domain 79 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range79Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range79Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range79 {R J : Nat}
    (hR : 79 ≤ R ∧ R < 84) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range79Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range79Keys erdos1011PriceN41FreshS8L5Range79Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range79

end ProofLab.Erdos1011N41
