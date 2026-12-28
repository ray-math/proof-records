import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range200Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range200Table : List Erdos1011PriceWitness := [
  ⟨200, 8, 6, 6, 22⟩,
  ⟨200, 64, 6, 6, 22⟩,
  ⟨200, 72, 6, 6, 28⟩,
  ⟨200, 128, 6, 8, 20⟩,
  ⟨200, 136, 4, 8, 28⟩,
  ⟨200, 192, 4, 8, 28⟩,
  ⟨200, 200, 0, 8, 24⟩,
  ⟨201, 1, 6, 6, 24⟩,
  ⟨201, 8, 6, 4, 24⟩,
  ⟨201, 9, 6, 6, 36⟩,
  ⟨201, 64, 6, 6, 24⟩,
  ⟨201, 72, 6, 6, 36⟩,
  ⟨201, 128, 6, 6, 24⟩,
  ⟨201, 129, 4, 6, 38⟩,
  ⟨201, 136, 4, 6, 38⟩,
  ⟨201, 137, 4, 8, 40⟩,
  ⟨201, 192, 4, 6, 38⟩,
  ⟨201, 200, 4, 8, 40⟩,
  ⟨202, 2, 6, 4, 26⟩,
  ⟨202, 8, 6, 4, 28⟩,
  ⟨202, 10, 6, 4, 40⟩,
  ⟨202, 64, 6, 4, 28⟩,
  ⟨202, 66, 6, 4, 40⟩,
  ⟨202, 72, 6, 4, 40⟩,
  ⟨202, 74, 6, 6, 40⟩,
  ⟨202, 128, 4, 8, 24⟩,
  ⟨202, 130, 4, 6, 36⟩,
  ⟨202, 136, 4, 8, 34⟩,
  ⟨202, 138, 2, 8, 38⟩,
  ⟨202, 192, 4, 8, 34⟩,
  ⟨202, 194, 2, 8, 38⟩,
  ⟨202, 200, 0, 8, 34⟩,
  ⟨202, 202, 0, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range200Keys : erdos1011PriceN41FreshS8L7Range200Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range200Domain 200 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range200Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range200Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range200 {R J : Nat}
    (hR : 200 ≤ R ∧ R < 203) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range200Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range200Keys erdos1011PriceN41FreshS8L7Range200Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range200

end ProofLab.Erdos1011N41
