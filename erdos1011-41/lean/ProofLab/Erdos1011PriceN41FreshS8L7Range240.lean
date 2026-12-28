import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range240Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range240Table : List Erdos1011PriceWitness := [
  ⟨240, 16, 6, 4, 24⟩,
  ⟨240, 32, 6, 6, 24⟩,
  ⟨240, 64, 6, 4, 24⟩,
  ⟨240, 80, 6, 6, 36⟩,
  ⟨240, 128, 6, 6, 24⟩,
  ⟨240, 144, 4, 6, 38⟩,
  ⟨240, 160, 4, 8, 36⟩,
  ⟨240, 192, 4, 6, 38⟩,
  ⟨240, 208, 4, 8, 42⟩,
  ⟨241, 1, 4, 4, 26⟩,
  ⟨241, 16, 4, 4, 26⟩,
  ⟨241, 17, 4, 4, 40⟩,
  ⟨241, 32, 4, 4, 26⟩,
  ⟨241, 33, 4, 6, 40⟩,
  ⟨241, 64, 4, 4, 26⟩,
  ⟨241, 80, 4, 6, 40⟩,
  ⟨241, 128, 4, 4, 26⟩,
  ⟨241, 129, 4, 6, 40⟩,
  ⟨241, 144, 4, 6, 40⟩,
  ⟨241, 145, 4, 6, 48⟩,
  ⟨241, 160, 4, 6, 40⟩,
  ⟨241, 161, 3, 6, 50⟩,
  ⟨241, 192, 4, 6, 40⟩,
  ⟨241, 208, 3, 6, 50⟩]

theorem erdos1011PriceN41FreshS8L7Range240Keys : erdos1011PriceN41FreshS8L7Range240Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range240Domain 240 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range240Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range240Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range240 {R J : Nat}
    (hR : 240 ≤ R ∧ R < 242) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range240Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range240Keys erdos1011PriceN41FreshS8L7Range240Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range240

end ProofLab.Erdos1011N41
