import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range63Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range63Table : List Erdos1011PriceWitness := [
  ⟨63, 1, 4, 4, 36⟩,
  ⟨63, 2, 4, 4, 36⟩,
  ⟨63, 4, 4, 4, 36⟩,
  ⟨63, 5, 4, 6, 54⟩,
  ⟨63, 8, 4, 4, 36⟩,
  ⟨63, 9, 4, 6, 54⟩,
  ⟨63, 10, 4, 6, 54⟩,
  ⟨63, 16, 4, 4, 36⟩,
  ⟨63, 18, 4, 6, 54⟩,
  ⟨63, 20, 4, 6, 54⟩,
  ⟨63, 32, 4, 4, 36⟩,
  ⟨63, 33, 4, 6, 54⟩,
  ⟨63, 34, 4, 6, 54⟩,
  ⟨63, 36, 4, 6, 54⟩,
  ⟨63, 37, 4, 8, 68⟩,
  ⟨63, 40, 4, 6, 54⟩,
  ⟨63, 41, 4, 8, 68⟩,
  ⟨63, 42, 4, 8, 68⟩,
  ⟨63, 48, 4, 6, 54⟩,
  ⟨63, 50, 4, 8, 68⟩,
  ⟨63, 52, 4, 8, 68⟩,
  ⟨64, 64, 0, 10, 10⟩,
  ⟨65, 1, 10, 8, 18⟩,
  ⟨65, 64, 8, 10, 18⟩,
  ⟨65, 65, 0, 10, 20⟩,
  ⟨66, 2, 10, 8, 18⟩,
  ⟨66, 64, 8, 10, 18⟩,
  ⟨66, 66, 0, 10, 20⟩,
  ⟨67, 1, 8, 8, 26⟩,
  ⟨67, 2, 8, 8, 26⟩,
  ⟨67, 64, 8, 8, 26⟩,
  ⟨67, 65, 6, 10, 36⟩,
  ⟨67, 66, 6, 10, 36⟩,
  ⟨68, 4, 10, 8, 18⟩,
  ⟨68, 64, 8, 10, 18⟩,
  ⟨68, 68, 0, 10, 20⟩]

theorem erdos1011PriceN41FreshS8L5Range63Keys : erdos1011PriceN41FreshS8L5Range63Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range63Domain 63 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range63Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range63Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range63 {R J : Nat}
    (hR : 63 ≤ R ∧ R < 69) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range63Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range63Keys erdos1011PriceN41FreshS8L5Range63Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range63

end ProofLab.Erdos1011N41
