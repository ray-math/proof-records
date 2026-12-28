import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range48Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range48Table : List Erdos1011PriceWitness := [
  ⟨48, 16, 10, 8, 18⟩,
  ⟨48, 32, 8, 10, 18⟩,
  ⟨48, 48, 0, 10, 20⟩,
  ⟨49, 1, 8, 8, 26⟩,
  ⟨49, 16, 8, 8, 26⟩,
  ⟨49, 32, 8, 8, 26⟩,
  ⟨49, 33, 6, 10, 36⟩,
  ⟨49, 48, 6, 10, 36⟩,
  ⟨50, 2, 8, 6, 28⟩,
  ⟨50, 16, 8, 6, 28⟩,
  ⟨50, 18, 8, 8, 36⟩,
  ⟨50, 32, 6, 10, 26⟩,
  ⟨50, 34, 6, 10, 34⟩,
  ⟨50, 48, 6, 10, 34⟩,
  ⟨50, 50, 0, 10, 30⟩,
  ⟨51, 1, 8, 8, 32⟩,
  ⟨51, 2, 8, 6, 32⟩,
  ⟨51, 16, 8, 6, 32⟩,
  ⟨51, 18, 6, 8, 48⟩,
  ⟨51, 32, 8, 8, 32⟩,
  ⟨51, 33, 6, 8, 48⟩,
  ⟨51, 34, 6, 8, 48⟩,
  ⟨51, 48, 6, 8, 48⟩,
  ⟨51, 50, 6, 8, 52⟩,
  ⟨52, 4, 8, 6, 28⟩,
  ⟨52, 16, 8, 6, 28⟩,
  ⟨52, 20, 8, 8, 36⟩,
  ⟨52, 32, 6, 10, 26⟩,
  ⟨52, 36, 6, 10, 34⟩,
  ⟨52, 48, 6, 10, 34⟩,
  ⟨52, 52, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range48Keys : erdos1011PriceN41FreshS8L5Range48Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range48Domain 48 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range48Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range48Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range48 {R J : Nat}
    (hR : 48 ≤ R ∧ R < 53) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range48Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range48Keys erdos1011PriceN41FreshS8L5Range48Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range48

end ProofLab.Erdos1011N41
