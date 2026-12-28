import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range79Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range79Table : List Erdos1011PriceWitness := [
  ⟨79, 1, 6, 6, 30⟩,
  ⟨79, 2, 6, 6, 30⟩,
  ⟨79, 4, 6, 6, 30⟩,
  ⟨79, 5, 4, 6, 48⟩,
  ⟨79, 8, 6, 4, 30⟩,
  ⟨79, 9, 4, 6, 48⟩,
  ⟨79, 10, 4, 6, 48⟩,
  ⟨79, 64, 6, 4, 30⟩,
  ⟨79, 66, 4, 6, 48⟩,
  ⟨79, 68, 4, 6, 48⟩,
  ⟨79, 72, 4, 6, 48⟩,
  ⟨79, 74, 4, 6, 56⟩,
  ⟨80, 16, 6, 6, 16⟩,
  ⟨80, 64, 6, 6, 16⟩,
  ⟨80, 80, 0, 8, 16⟩,
  ⟨81, 1, 6, 8, 22⟩,
  ⟨81, 16, 8, 6, 22⟩,
  ⟨81, 17, 6, 8, 30⟩,
  ⟨81, 64, 6, 6, 24⟩,
  ⟨81, 80, 6, 8, 32⟩,
  ⟨82, 2, 6, 6, 22⟩,
  ⟨82, 16, 6, 6, 22⟩,
  ⟨82, 18, 4, 6, 28⟩,
  ⟨82, 64, 6, 6, 22⟩,
  ⟨82, 66, 6, 6, 30⟩,
  ⟨82, 80, 6, 6, 30⟩,
  ⟨82, 82, 0, 8, 24⟩,
  ⟨83, 1, 6, 8, 28⟩,
  ⟨83, 2, 6, 6, 30⟩,
  ⟨83, 16, 6, 4, 30⟩,
  ⟨83, 17, 6, 8, 42⟩,
  ⟨83, 18, 6, 6, 42⟩,
  ⟨83, 64, 6, 6, 30⟩,
  ⟨83, 66, 6, 6, 44⟩,
  ⟨83, 80, 6, 6, 44⟩,
  ⟨83, 82, 6, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L7Range79Keys : erdos1011PriceN41FreshS8L7Range79Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range79Domain 79 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range79Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range79Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range79 {R J : Nat}
    (hR : 79 ≤ R ∧ R < 84) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range79Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range79Keys erdos1011PriceN41FreshS8L7Range79Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range79

end ProofLab.Erdos1011N41
