import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range218Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range218Table : List Erdos1011PriceWitness := [
  ⟨218, 2, 6, 2, 32⟩,
  ⟨218, 8, 6, 4, 34⟩,
  ⟨218, 10, 6, 4, 52⟩,
  ⟨218, 16, 6, 4, 34⟩,
  ⟨218, 18, 6, 4, 52⟩,
  ⟨218, 64, 6, 6, 34⟩,
  ⟨218, 66, 4, 6, 52⟩,
  ⟨218, 72, 4, 6, 52⟩,
  ⟨218, 74, 4, 6, 60⟩,
  ⟨218, 80, 4, 6, 52⟩,
  ⟨218, 82, 4, 6, 60⟩,
  ⟨218, 128, 6, 6, 34⟩,
  ⟨218, 130, 4, 6, 52⟩,
  ⟨218, 136, 4, 6, 52⟩,
  ⟨218, 138, 4, 6, 60⟩,
  ⟨218, 144, 4, 6, 52⟩,
  ⟨218, 146, 4, 6, 60⟩,
  ⟨218, 192, 4, 8, 46⟩,
  ⟨218, 194, 2, 8, 54⟩,
  ⟨218, 200, 2, 8, 52⟩,
  ⟨218, 202, 2, 8, 54⟩,
  ⟨218, 208, 2, 8, 52⟩,
  ⟨218, 210, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range218Keys : erdos1011PriceN41FreshS8L5Range218Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range218Domain 218 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range218Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range218Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range218 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 219) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range218Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range218Keys erdos1011PriceN41FreshS8L5Range218Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range218

end ProofLab.Erdos1011N41
