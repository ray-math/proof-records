import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range192Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range192Table : List Erdos1011PriceWitness := [
  ⟨192, 64, 8, 6, 14⟩,
  ⟨192, 128, 6, 8, 14⟩,
  ⟨192, 192, 0, 8, 16⟩,
  ⟨193, 1, 6, 6, 20⟩,
  ⟨193, 64, 6, 6, 20⟩,
  ⟨193, 128, 6, 6, 20⟩,
  ⟨193, 129, 6, 8, 28⟩,
  ⟨193, 192, 6, 8, 28⟩,
  ⟨194, 2, 8, 4, 22⟩,
  ⟨194, 64, 8, 4, 22⟩,
  ⟨194, 66, 8, 6, 28⟩,
  ⟨194, 128, 4, 8, 20⟩,
  ⟨194, 130, 4, 8, 26⟩,
  ⟨194, 192, 4, 8, 26⟩,
  ⟨194, 194, 0, 8, 24⟩,
  ⟨195, 1, 6, 6, 24⟩,
  ⟨195, 2, 6, 4, 24⟩,
  ⟨195, 64, 6, 4, 24⟩,
  ⟨195, 66, 6, 6, 36⟩,
  ⟨195, 128, 6, 6, 24⟩,
  ⟨195, 129, 4, 8, 36⟩,
  ⟨195, 130, 4, 6, 38⟩,
  ⟨195, 192, 4, 6, 38⟩,
  ⟨195, 194, 4, 8, 42⟩,
  ⟨196, 4, 6, 6, 22⟩,
  ⟨196, 64, 6, 6, 22⟩,
  ⟨196, 68, 6, 6, 28⟩,
  ⟨196, 128, 6, 8, 20⟩,
  ⟨196, 132, 4, 8, 28⟩,
  ⟨196, 192, 4, 8, 28⟩,
  ⟨196, 196, 0, 8, 24⟩]

theorem erdos1011PriceN41FreshS8L7Range192Keys : erdos1011PriceN41FreshS8L7Range192Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range192Domain 192 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range192Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range192Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range192 {R J : Nat}
    (hR : 192 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range192Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range192Keys erdos1011PriceN41FreshS8L7Range192Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range192

end ProofLab.Erdos1011N41
