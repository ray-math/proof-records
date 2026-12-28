import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range69Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range69Table : List Erdos1011PriceWitness := [
  ⟨69, 1, 8, 6, 28⟩,
  ⟨69, 4, 8, 6, 28⟩,
  ⟨69, 5, 8, 8, 36⟩,
  ⟨69, 64, 6, 10, 26⟩,
  ⟨69, 65, 6, 10, 34⟩,
  ⟨69, 68, 6, 10, 34⟩,
  ⟨69, 69, 0, 10, 30⟩,
  ⟨70, 2, 8, 8, 26⟩,
  ⟨70, 4, 8, 8, 26⟩,
  ⟨70, 64, 8, 8, 26⟩,
  ⟨70, 66, 6, 10, 36⟩,
  ⟨70, 68, 6, 10, 36⟩,
  ⟨71, 1, 8, 6, 32⟩,
  ⟨71, 2, 8, 8, 32⟩,
  ⟨71, 4, 8, 6, 32⟩,
  ⟨71, 5, 6, 8, 48⟩,
  ⟨71, 64, 8, 8, 32⟩,
  ⟨71, 65, 6, 8, 48⟩,
  ⟨71, 66, 6, 8, 48⟩,
  ⟨71, 68, 6, 8, 48⟩,
  ⟨71, 69, 6, 8, 52⟩,
  ⟨72, 8, 10, 8, 18⟩,
  ⟨72, 64, 8, 10, 18⟩,
  ⟨72, 72, 0, 10, 20⟩,
  ⟨73, 1, 8, 6, 28⟩,
  ⟨73, 8, 8, 6, 28⟩,
  ⟨73, 9, 8, 8, 36⟩,
  ⟨73, 64, 6, 10, 26⟩,
  ⟨73, 65, 6, 10, 34⟩,
  ⟨73, 72, 6, 10, 34⟩,
  ⟨73, 73, 0, 10, 30⟩,
  ⟨74, 2, 8, 6, 28⟩,
  ⟨74, 8, 8, 6, 28⟩,
  ⟨74, 10, 8, 8, 36⟩,
  ⟨74, 64, 6, 10, 26⟩,
  ⟨74, 66, 6, 10, 34⟩,
  ⟨74, 72, 6, 10, 34⟩,
  ⟨74, 74, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range69Keys : erdos1011PriceN41FreshS8L5Range69Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range69Domain 69 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range69Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range69Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range69 {R J : Nat}
    (hR : 69 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range69Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range69Keys erdos1011PriceN41FreshS8L5Range69Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range69

end ProofLab.Erdos1011N41
