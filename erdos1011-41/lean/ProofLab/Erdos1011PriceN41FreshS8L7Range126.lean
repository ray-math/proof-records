import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range126Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range126Table : List Erdos1011PriceWitness := [
  ⟨126, 2, 4, 2, 32⟩,
  ⟨126, 4, 4, 4, 32⟩,
  ⟨126, 8, 4, 4, 32⟩,
  ⟨126, 10, 4, 4, 50⟩,
  ⟨126, 16, 4, 4, 32⟩,
  ⟨126, 18, 4, 4, 50⟩,
  ⟨126, 20, 4, 6, 50⟩,
  ⟨126, 32, 4, 4, 32⟩,
  ⟨126, 34, 4, 4, 50⟩,
  ⟨126, 36, 3, 6, 50⟩,
  ⟨126, 40, 4, 6, 50⟩,
  ⟨126, 42, 3, 6, 62⟩,
  ⟨126, 64, 4, 2, 32⟩,
  ⟨126, 66, 4, 4, 50⟩,
  ⟨126, 68, 4, 4, 50⟩,
  ⟨126, 72, 4, 4, 50⟩,
  ⟨126, 74, 4, 6, 62⟩,
  ⟨126, 80, 4, 4, 50⟩,
  ⟨126, 82, 4, 6, 62⟩,
  ⟨126, 84, 3, 6, 62⟩]

theorem erdos1011PriceN41FreshS8L7Range126Keys : erdos1011PriceN41FreshS8L7Range126Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range126Domain 126 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range126Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range126Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range126 {R J : Nat}
    (hR : 126 ≤ R ∧ R < 127) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range126Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range126Keys erdos1011PriceN41FreshS8L7Range126Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range126

end ProofLab.Erdos1011N41
