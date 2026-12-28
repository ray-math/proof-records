import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range31Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range31Table : List Erdos1011PriceWitness := [
  ⟨31, 1, 6, 6, 40⟩,
  ⟨31, 2, 6, 6, 40⟩,
  ⟨31, 4, 6, 6, 40⟩,
  ⟨31, 5, 6, 8, 60⟩,
  ⟨31, 8, 6, 6, 40⟩,
  ⟨31, 9, 6, 8, 60⟩,
  ⟨31, 10, 6, 8, 60⟩,
  ⟨31, 16, 6, 6, 40⟩,
  ⟨31, 18, 6, 8, 60⟩,
  ⟨31, 20, 6, 8, 60⟩,
  ⟨32, 32, 0, 10, 10⟩,
  ⟨33, 1, 10, 8, 18⟩,
  ⟨33, 32, 8, 10, 18⟩,
  ⟨33, 33, 0, 10, 20⟩,
  ⟨34, 2, 10, 8, 18⟩,
  ⟨34, 32, 8, 10, 18⟩,
  ⟨34, 34, 0, 10, 20⟩,
  ⟨35, 1, 8, 8, 26⟩,
  ⟨35, 2, 8, 8, 26⟩,
  ⟨35, 32, 8, 8, 26⟩,
  ⟨35, 33, 6, 10, 36⟩,
  ⟨35, 34, 6, 10, 36⟩,
  ⟨36, 4, 10, 8, 18⟩,
  ⟨36, 32, 8, 10, 18⟩,
  ⟨36, 36, 0, 10, 20⟩,
  ⟨37, 1, 8, 6, 28⟩,
  ⟨37, 4, 8, 6, 28⟩,
  ⟨37, 5, 8, 8, 36⟩,
  ⟨37, 32, 6, 10, 26⟩,
  ⟨37, 33, 6, 10, 34⟩,
  ⟨37, 36, 6, 10, 34⟩,
  ⟨37, 37, 0, 10, 30⟩,
  ⟨38, 2, 8, 8, 26⟩,
  ⟨38, 4, 8, 8, 26⟩,
  ⟨38, 32, 8, 8, 26⟩,
  ⟨38, 34, 6, 10, 36⟩,
  ⟨38, 36, 6, 10, 36⟩]

theorem erdos1011PriceN41FreshS8L5Range31Keys : erdos1011PriceN41FreshS8L5Range31Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range31Domain 31 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range31Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range31Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range31 {R J : Nat}
    (hR : 31 ≤ R ∧ R < 39) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range31Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range31Keys erdos1011PriceN41FreshS8L5Range31Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range31

end ProofLab.Erdos1011N41
