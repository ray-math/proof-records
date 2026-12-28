import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range145Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range145Table : List Erdos1011PriceWitness := [
  ⟨145, 1, 8, 8, 26⟩,
  ⟨145, 16, 8, 8, 26⟩,
  ⟨145, 128, 8, 8, 26⟩,
  ⟨145, 129, 6, 10, 36⟩,
  ⟨145, 144, 6, 10, 36⟩,
  ⟨146, 2, 8, 6, 28⟩,
  ⟨146, 16, 8, 6, 28⟩,
  ⟨146, 18, 8, 8, 36⟩,
  ⟨146, 128, 6, 10, 26⟩,
  ⟨146, 130, 6, 10, 34⟩,
  ⟨146, 144, 6, 10, 34⟩,
  ⟨146, 146, 0, 10, 30⟩,
  ⟨147, 1, 8, 8, 32⟩,
  ⟨147, 2, 8, 6, 32⟩,
  ⟨147, 16, 8, 6, 32⟩,
  ⟨147, 18, 6, 8, 48⟩,
  ⟨147, 128, 8, 8, 32⟩,
  ⟨147, 129, 6, 8, 48⟩,
  ⟨147, 130, 6, 8, 48⟩,
  ⟨147, 144, 6, 8, 48⟩,
  ⟨147, 146, 6, 8, 52⟩,
  ⟨148, 4, 8, 6, 28⟩,
  ⟨148, 16, 8, 6, 28⟩,
  ⟨148, 20, 8, 8, 36⟩,
  ⟨148, 128, 6, 10, 26⟩,
  ⟨148, 132, 6, 10, 34⟩,
  ⟨148, 144, 6, 10, 34⟩,
  ⟨148, 148, 0, 10, 30⟩,
  ⟨149, 1, 8, 6, 34⟩,
  ⟨149, 4, 8, 4, 32⟩,
  ⟨149, 5, 8, 6, 50⟩,
  ⟨149, 16, 8, 6, 34⟩,
  ⟨149, 20, 8, 6, 50⟩,
  ⟨149, 128, 6, 8, 32⟩,
  ⟨149, 129, 6, 8, 46⟩,
  ⟨149, 132, 6, 8, 46⟩,
  ⟨149, 133, 6, 8, 50⟩,
  ⟨149, 144, 6, 8, 46⟩,
  ⟨149, 148, 6, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range145Keys : erdos1011PriceN41FreshS8L5Range145Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range145Domain 145 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range145Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range145Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range145 {R J : Nat}
    (hR : 145 ≤ R ∧ R < 150) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range145Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range145Keys erdos1011PriceN41FreshS8L5Range145Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range145

end ProofLab.Erdos1011N41
