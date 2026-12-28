import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range56Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range56Table : List Erdos1011PriceWitness := [
  ⟨56, 8, 8, 8, 26⟩,
  ⟨56, 16, 8, 8, 26⟩,
  ⟨56, 32, 8, 8, 26⟩,
  ⟨56, 40, 6, 10, 36⟩,
  ⟨56, 48, 6, 10, 36⟩,
  ⟨57, 1, 8, 6, 32⟩,
  ⟨57, 8, 8, 6, 32⟩,
  ⟨57, 9, 6, 8, 48⟩,
  ⟨57, 16, 8, 8, 32⟩,
  ⟨57, 32, 8, 8, 32⟩,
  ⟨57, 33, 6, 8, 48⟩,
  ⟨57, 40, 6, 8, 48⟩,
  ⟨57, 41, 6, 8, 52⟩,
  ⟨57, 48, 6, 8, 48⟩,
  ⟨58, 2, 8, 4, 32⟩,
  ⟨58, 8, 8, 6, 34⟩,
  ⟨58, 10, 8, 6, 50⟩,
  ⟨58, 16, 8, 6, 34⟩,
  ⟨58, 18, 8, 6, 50⟩,
  ⟨58, 32, 6, 8, 32⟩,
  ⟨58, 34, 6, 8, 46⟩,
  ⟨58, 40, 6, 8, 46⟩,
  ⟨58, 42, 6, 8, 50⟩,
  ⟨58, 48, 6, 8, 46⟩,
  ⟨58, 50, 6, 8, 50⟩,
  ⟨59, 1, 6, 6, 36⟩,
  ⟨59, 2, 6, 4, 36⟩,
  ⟨59, 8, 6, 4, 36⟩,
  ⟨59, 9, 6, 6, 56⟩,
  ⟨59, 10, 6, 6, 56⟩,
  ⟨59, 16, 6, 6, 36⟩,
  ⟨59, 18, 6, 6, 56⟩,
  ⟨59, 32, 6, 6, 36⟩,
  ⟨59, 33, 4, 8, 56⟩,
  ⟨59, 34, 6, 6, 56⟩,
  ⟨59, 40, 6, 6, 56⟩,
  ⟨59, 41, 4, 8, 64⟩,
  ⟨59, 42, 6, 8, 66⟩,
  ⟨59, 48, 4, 8, 56⟩,
  ⟨59, 50, 4, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range56Keys : erdos1011PriceN41FreshS8L5Range56Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range56Domain 56 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range56Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range56Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range56 {R J : Nat}
    (hR : 56 ≤ R ∧ R < 60) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range56Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range56Keys erdos1011PriceN41FreshS8L5Range56Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range56

end ProofLab.Erdos1011N41
