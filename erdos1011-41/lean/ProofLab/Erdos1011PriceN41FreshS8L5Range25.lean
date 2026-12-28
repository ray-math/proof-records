import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range25Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range25Table : List Erdos1011PriceWitness := [
  ⟨25, 1, 10, 8, 30⟩,
  ⟨25, 8, 10, 8, 30⟩,
  ⟨25, 9, 8, 10, 40⟩,
  ⟨25, 16, 8, 10, 30⟩,
  ⟨26, 2, 8, 6, 28⟩,
  ⟨26, 8, 8, 8, 28⟩,
  ⟨26, 10, 8, 8, 38⟩,
  ⟨26, 16, 8, 8, 28⟩,
  ⟨26, 18, 8, 8, 38⟩,
  ⟨27, 1, 8, 8, 36⟩,
  ⟨27, 2, 8, 6, 36⟩,
  ⟨27, 8, 8, 6, 36⟩,
  ⟨27, 9, 8, 8, 54⟩,
  ⟨27, 10, 8, 8, 54⟩,
  ⟨27, 16, 8, 8, 36⟩,
  ⟨27, 18, 8, 8, 54⟩,
  ⟨28, 4, 10, 8, 30⟩,
  ⟨28, 8, 8, 10, 30⟩,
  ⟨28, 16, 10, 8, 30⟩,
  ⟨28, 20, 8, 10, 40⟩,
  ⟨29, 1, 8, 6, 36⟩,
  ⟨29, 4, 8, 6, 36⟩,
  ⟨29, 5, 8, 8, 54⟩,
  ⟨29, 8, 8, 8, 36⟩,
  ⟨29, 9, 8, 8, 54⟩,
  ⟨29, 16, 8, 8, 36⟩,
  ⟨29, 20, 8, 8, 54⟩,
  ⟨30, 2, 8, 6, 36⟩,
  ⟨30, 4, 8, 8, 36⟩,
  ⟨30, 8, 8, 8, 36⟩,
  ⟨30, 10, 8, 8, 54⟩,
  ⟨30, 16, 8, 6, 36⟩,
  ⟨30, 18, 8, 8, 54⟩,
  ⟨30, 20, 8, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range25Keys : erdos1011PriceN41FreshS8L5Range25Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range25Domain 25 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range25Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range25Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range25 {R J : Nat}
    (hR : 25 ≤ R ∧ R < 31) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range25Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range25Keys erdos1011PriceN41FreshS8L5Range25Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range25

end ProofLab.Erdos1011N41
