import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range39Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range39Table : List Erdos1011PriceWitness := [
  ⟨39, 1, 8, 6, 32⟩,
  ⟨39, 2, 8, 8, 32⟩,
  ⟨39, 4, 8, 6, 32⟩,
  ⟨39, 5, 6, 8, 48⟩,
  ⟨39, 32, 8, 8, 32⟩,
  ⟨39, 33, 6, 8, 48⟩,
  ⟨39, 34, 6, 8, 48⟩,
  ⟨39, 36, 6, 8, 48⟩,
  ⟨39, 37, 6, 8, 52⟩,
  ⟨40, 8, 10, 8, 18⟩,
  ⟨40, 32, 8, 10, 18⟩,
  ⟨40, 40, 0, 10, 20⟩,
  ⟨41, 1, 8, 6, 28⟩,
  ⟨41, 8, 8, 6, 28⟩,
  ⟨41, 9, 8, 8, 36⟩,
  ⟨41, 32, 6, 10, 26⟩,
  ⟨41, 33, 6, 10, 34⟩,
  ⟨41, 40, 6, 10, 34⟩,
  ⟨41, 41, 0, 10, 30⟩,
  ⟨42, 2, 8, 6, 28⟩,
  ⟨42, 8, 8, 6, 28⟩,
  ⟨42, 10, 8, 8, 36⟩,
  ⟨42, 32, 6, 10, 26⟩,
  ⟨42, 34, 6, 10, 34⟩,
  ⟨42, 40, 6, 10, 34⟩,
  ⟨42, 42, 0, 10, 30⟩,
  ⟨43, 1, 8, 6, 34⟩,
  ⟨43, 2, 8, 6, 34⟩,
  ⟨43, 8, 8, 4, 32⟩,
  ⟨43, 9, 8, 6, 50⟩,
  ⟨43, 10, 8, 6, 50⟩,
  ⟨43, 32, 6, 8, 32⟩,
  ⟨43, 33, 6, 8, 46⟩,
  ⟨43, 34, 6, 8, 46⟩,
  ⟨43, 40, 6, 8, 46⟩,
  ⟨43, 41, 6, 8, 50⟩,
  ⟨43, 42, 6, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range39Keys : erdos1011PriceN41FreshS8L5Range39Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range39Domain 39 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range39Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range39Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range39 {R J : Nat}
    (hR : 39 ≤ R ∧ R < 44) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range39Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range39Keys erdos1011PriceN41FreshS8L5Range39Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range39

end ProofLab.Erdos1011N41
