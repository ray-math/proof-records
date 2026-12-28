import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range60Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range60Table : List Erdos1011PriceWitness := [
  ⟨60, 4, 8, 6, 32⟩,
  ⟨60, 8, 8, 8, 32⟩,
  ⟨60, 16, 8, 6, 32⟩,
  ⟨60, 20, 6, 8, 48⟩,
  ⟨60, 32, 8, 8, 32⟩,
  ⟨60, 36, 6, 8, 48⟩,
  ⟨60, 40, 6, 8, 48⟩,
  ⟨60, 48, 6, 8, 48⟩,
  ⟨60, 52, 6, 8, 52⟩,
  ⟨61, 1, 6, 4, 36⟩,
  ⟨61, 4, 6, 4, 36⟩,
  ⟨61, 5, 6, 6, 56⟩,
  ⟨61, 8, 6, 6, 36⟩,
  ⟨61, 9, 6, 6, 56⟩,
  ⟨61, 16, 6, 6, 36⟩,
  ⟨61, 20, 6, 6, 56⟩,
  ⟨61, 32, 6, 6, 36⟩,
  ⟨61, 33, 6, 6, 56⟩,
  ⟨61, 36, 6, 6, 56⟩,
  ⟨61, 37, 6, 8, 66⟩,
  ⟨61, 40, 4, 8, 56⟩,
  ⟨61, 41, 4, 8, 64⟩,
  ⟨61, 48, 4, 8, 56⟩,
  ⟨61, 52, 4, 8, 64⟩,
  ⟨62, 2, 6, 4, 36⟩,
  ⟨62, 4, 6, 6, 36⟩,
  ⟨62, 8, 6, 6, 36⟩,
  ⟨62, 10, 6, 6, 56⟩,
  ⟨62, 16, 6, 4, 36⟩,
  ⟨62, 18, 6, 6, 56⟩,
  ⟨62, 20, 6, 6, 56⟩,
  ⟨62, 32, 6, 6, 36⟩,
  ⟨62, 34, 6, 6, 56⟩,
  ⟨62, 36, 4, 8, 56⟩,
  ⟨62, 40, 4, 8, 56⟩,
  ⟨62, 42, 4, 8, 64⟩,
  ⟨62, 48, 6, 6, 56⟩,
  ⟨62, 50, 6, 8, 66⟩,
  ⟨62, 52, 4, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range60Keys : erdos1011PriceN41FreshS8L5Range60Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range60Domain 60 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range60Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range60Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range60 {R J : Nat}
    (hR : 60 ≤ R ∧ R < 63) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range60Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range60Keys erdos1011PriceN41FreshS8L5Range60Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range60

end ProofLab.Erdos1011N41
