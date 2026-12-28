import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range216Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range216Table : List Erdos1011PriceWitness := [
  ⟨216, 8, 6, 6, 26⟩,
  ⟨216, 16, 6, 4, 26⟩,
  ⟨216, 64, 6, 4, 24⟩,
  ⟨216, 72, 6, 6, 38⟩,
  ⟨216, 80, 6, 6, 38⟩,
  ⟨216, 128, 4, 6, 26⟩,
  ⟨216, 136, 4, 8, 34⟩,
  ⟨216, 144, 4, 6, 36⟩,
  ⟨216, 192, 4, 6, 36⟩,
  ⟨216, 200, 4, 8, 38⟩,
  ⟨216, 208, 4, 8, 40⟩,
  ⟨217, 1, 4, 4, 28⟩,
  ⟨217, 8, 4, 4, 28⟩,
  ⟨217, 9, 4, 6, 40⟩,
  ⟨217, 16, 4, 4, 28⟩,
  ⟨217, 17, 4, 4, 42⟩,
  ⟨217, 64, 4, 4, 28⟩,
  ⟨217, 72, 4, 4, 42⟩,
  ⟨217, 80, 4, 4, 44⟩,
  ⟨217, 128, 4, 6, 26⟩,
  ⟨217, 129, 4, 6, 40⟩,
  ⟨217, 136, 4, 6, 40⟩,
  ⟨217, 137, 3, 6, 46⟩,
  ⟨217, 144, 4, 6, 40⟩,
  ⟨217, 145, 3, 6, 47⟩,
  ⟨217, 192, 4, 6, 40⟩,
  ⟨217, 200, 3, 6, 47⟩,
  ⟨217, 208, 3, 6, 50⟩]

theorem erdos1011PriceN41FreshS8L7Range216Keys : erdos1011PriceN41FreshS8L7Range216Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range216Domain 216 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range216Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range216Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range216 {R J : Nat}
    (hR : 216 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range216Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range216Keys erdos1011PriceN41FreshS8L7Range216Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range216

end ProofLab.Erdos1011N41
