import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range138Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range138Table : List Erdos1011PriceWitness := [
  ⟨138, 2, 8, 4, 22⟩,
  ⟨138, 8, 8, 4, 22⟩,
  ⟨138, 10, 8, 6, 28⟩,
  ⟨138, 128, 4, 8, 20⟩,
  ⟨138, 130, 4, 8, 26⟩,
  ⟨138, 136, 4, 8, 26⟩,
  ⟨138, 138, 0, 8, 24⟩,
  ⟨139, 1, 6, 6, 26⟩,
  ⟨139, 2, 6, 4, 26⟩,
  ⟨139, 8, 6, 4, 24⟩,
  ⟨139, 9, 6, 6, 38⟩,
  ⟨139, 10, 6, 6, 38⟩,
  ⟨139, 128, 4, 6, 26⟩,
  ⟨139, 129, 4, 8, 34⟩,
  ⟨139, 130, 4, 6, 36⟩,
  ⟨139, 136, 4, 6, 36⟩,
  ⟨139, 137, 4, 8, 38⟩,
  ⟨139, 138, 4, 8, 40⟩,
  ⟨140, 4, 6, 6, 20⟩,
  ⟨140, 8, 6, 6, 20⟩,
  ⟨140, 128, 6, 6, 20⟩,
  ⟨140, 132, 6, 8, 28⟩,
  ⟨140, 136, 6, 8, 28⟩,
  ⟨141, 1, 6, 4, 24⟩,
  ⟨141, 4, 6, 4, 26⟩,
  ⟨141, 5, 6, 6, 38⟩,
  ⟨141, 8, 6, 6, 26⟩,
  ⟨141, 9, 6, 6, 38⟩,
  ⟨141, 128, 4, 6, 26⟩,
  ⟨141, 129, 4, 6, 36⟩,
  ⟨141, 132, 4, 6, 36⟩,
  ⟨141, 133, 4, 8, 40⟩,
  ⟨141, 136, 4, 8, 34⟩,
  ⟨141, 137, 4, 8, 38⟩]

theorem erdos1011PriceN41FreshS8L7Range138Keys : erdos1011PriceN41FreshS8L7Range138Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range138Domain 138 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range138Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range138Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range138 {R J : Nat}
    (hR : 138 ≤ R ∧ R < 142) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range138Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range138Keys erdos1011PriceN41FreshS8L7Range138Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range138

end ProofLab.Erdos1011N41
