import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range128Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range128Table : List Erdos1011PriceWitness := [
  ⟨128, 128, 0, 10, 10⟩,
  ⟨129, 1, 10, 8, 18⟩,
  ⟨129, 128, 8, 10, 18⟩,
  ⟨129, 129, 0, 10, 20⟩,
  ⟨130, 2, 10, 8, 18⟩,
  ⟨130, 128, 8, 10, 18⟩,
  ⟨130, 130, 0, 10, 20⟩,
  ⟨131, 1, 8, 8, 26⟩,
  ⟨131, 2, 8, 8, 26⟩,
  ⟨131, 128, 8, 8, 26⟩,
  ⟨131, 129, 6, 10, 36⟩,
  ⟨131, 130, 6, 10, 36⟩,
  ⟨132, 4, 10, 8, 18⟩,
  ⟨132, 128, 8, 10, 18⟩,
  ⟨132, 132, 0, 10, 20⟩,
  ⟨133, 1, 8, 6, 28⟩,
  ⟨133, 4, 8, 6, 28⟩,
  ⟨133, 5, 8, 8, 36⟩,
  ⟨133, 128, 6, 10, 26⟩,
  ⟨133, 129, 6, 10, 34⟩,
  ⟨133, 132, 6, 10, 34⟩,
  ⟨133, 133, 0, 10, 30⟩,
  ⟨134, 2, 8, 8, 26⟩,
  ⟨134, 4, 8, 8, 26⟩,
  ⟨134, 128, 8, 8, 26⟩,
  ⟨134, 130, 6, 10, 36⟩,
  ⟨134, 132, 6, 10, 36⟩,
  ⟨135, 1, 8, 6, 32⟩,
  ⟨135, 2, 8, 8, 32⟩,
  ⟨135, 4, 8, 6, 32⟩,
  ⟨135, 5, 6, 8, 48⟩,
  ⟨135, 128, 8, 8, 32⟩,
  ⟨135, 129, 6, 8, 48⟩,
  ⟨135, 130, 6, 8, 48⟩,
  ⟨135, 132, 6, 8, 48⟩,
  ⟨135, 133, 6, 8, 52⟩,
  ⟨136, 8, 10, 8, 18⟩,
  ⟨136, 128, 8, 10, 18⟩,
  ⟨136, 136, 0, 10, 20⟩]

theorem erdos1011PriceN41FreshS8L5Range128Keys : erdos1011PriceN41FreshS8L5Range128Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range128Domain 128 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range128Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range128Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range128 {R J : Nat}
    (hR : 128 ≤ R ∧ R < 137) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range128Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range128Keys erdos1011PriceN41FreshS8L5Range128Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range128

end ProofLab.Erdos1011N41
