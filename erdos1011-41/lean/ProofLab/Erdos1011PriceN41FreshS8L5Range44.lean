import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range44Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range44Table : List Erdos1011PriceWitness := [
  ⟨44, 4, 8, 8, 26⟩,
  ⟨44, 8, 8, 8, 26⟩,
  ⟨44, 32, 8, 8, 26⟩,
  ⟨44, 36, 6, 10, 36⟩,
  ⟨44, 40, 6, 10, 36⟩,
  ⟨45, 1, 8, 4, 32⟩,
  ⟨45, 4, 8, 6, 34⟩,
  ⟨45, 5, 8, 6, 50⟩,
  ⟨45, 8, 8, 6, 34⟩,
  ⟨45, 9, 8, 6, 50⟩,
  ⟨45, 32, 6, 8, 32⟩,
  ⟨45, 33, 6, 8, 46⟩,
  ⟨45, 36, 6, 8, 46⟩,
  ⟨45, 37, 6, 8, 50⟩,
  ⟨45, 40, 6, 8, 46⟩,
  ⟨45, 41, 6, 8, 50⟩,
  ⟨46, 2, 8, 6, 32⟩,
  ⟨46, 4, 8, 8, 32⟩,
  ⟨46, 8, 8, 6, 32⟩,
  ⟨46, 10, 6, 8, 48⟩,
  ⟨46, 32, 8, 8, 32⟩,
  ⟨46, 34, 6, 8, 48⟩,
  ⟨46, 36, 6, 8, 48⟩,
  ⟨46, 40, 6, 8, 48⟩,
  ⟨46, 42, 6, 8, 52⟩,
  ⟨47, 1, 6, 4, 36⟩,
  ⟨47, 2, 6, 6, 36⟩,
  ⟨47, 4, 6, 6, 36⟩,
  ⟨47, 5, 6, 6, 56⟩,
  ⟨47, 8, 6, 4, 36⟩,
  ⟨47, 9, 6, 6, 56⟩,
  ⟨47, 10, 6, 6, 56⟩,
  ⟨47, 32, 6, 6, 36⟩,
  ⟨47, 33, 6, 6, 56⟩,
  ⟨47, 34, 4, 8, 56⟩,
  ⟨47, 36, 4, 8, 56⟩,
  ⟨47, 37, 4, 8, 64⟩,
  ⟨47, 40, 6, 6, 56⟩,
  ⟨47, 41, 6, 8, 66⟩,
  ⟨47, 42, 4, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range44Keys : erdos1011PriceN41FreshS8L5Range44Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range44Domain 44 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range44Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range44Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range44 {R J : Nat}
    (hR : 44 ≤ R ∧ R < 48) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range44Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range44Keys erdos1011PriceN41FreshS8L5Range44Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range44

end ProofLab.Erdos1011N41
