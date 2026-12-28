import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range157Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range157Table : List Erdos1011PriceWitness := [
  ⟨157, 1, 6, 4, 36⟩,
  ⟨157, 4, 6, 4, 36⟩,
  ⟨157, 5, 6, 6, 56⟩,
  ⟨157, 8, 6, 6, 36⟩,
  ⟨157, 9, 6, 6, 56⟩,
  ⟨157, 16, 6, 6, 36⟩,
  ⟨157, 20, 6, 6, 56⟩,
  ⟨157, 128, 6, 6, 36⟩,
  ⟨157, 129, 6, 6, 56⟩,
  ⟨157, 132, 6, 6, 56⟩,
  ⟨157, 133, 6, 8, 66⟩,
  ⟨157, 136, 4, 8, 56⟩,
  ⟨157, 137, 4, 8, 64⟩,
  ⟨157, 144, 4, 8, 56⟩,
  ⟨157, 148, 4, 8, 64⟩,
  ⟨158, 2, 6, 4, 36⟩,
  ⟨158, 4, 6, 6, 36⟩,
  ⟨158, 8, 6, 6, 36⟩,
  ⟨158, 10, 6, 6, 56⟩,
  ⟨158, 16, 6, 4, 36⟩,
  ⟨158, 18, 6, 6, 56⟩,
  ⟨158, 20, 6, 6, 56⟩,
  ⟨158, 128, 6, 6, 36⟩,
  ⟨158, 130, 6, 6, 56⟩,
  ⟨158, 132, 4, 8, 56⟩,
  ⟨158, 136, 4, 8, 56⟩,
  ⟨158, 138, 4, 8, 64⟩,
  ⟨158, 144, 6, 6, 56⟩,
  ⟨158, 146, 6, 8, 66⟩,
  ⟨158, 148, 4, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range157Keys : erdos1011PriceN41FreshS8L5Range157Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range157Domain 157 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range157Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range157Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range157 {R J : Nat}
    (hR : 157 ≤ R ∧ R < 159) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range157Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range157Keys erdos1011PriceN41FreshS8L5Range157Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range157

end ProofLab.Erdos1011N41
