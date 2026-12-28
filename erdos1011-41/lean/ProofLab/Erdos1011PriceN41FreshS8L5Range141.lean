import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range141Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range141Table : List Erdos1011PriceWitness := [
  ⟨141, 1, 8, 4, 32⟩,
  ⟨141, 4, 8, 6, 34⟩,
  ⟨141, 5, 8, 6, 50⟩,
  ⟨141, 8, 8, 6, 34⟩,
  ⟨141, 9, 8, 6, 50⟩,
  ⟨141, 128, 6, 8, 32⟩,
  ⟨141, 129, 6, 8, 46⟩,
  ⟨141, 132, 6, 8, 46⟩,
  ⟨141, 133, 6, 8, 50⟩,
  ⟨141, 136, 6, 8, 46⟩,
  ⟨141, 137, 6, 8, 50⟩,
  ⟨142, 2, 8, 6, 32⟩,
  ⟨142, 4, 8, 8, 32⟩,
  ⟨142, 8, 8, 6, 32⟩,
  ⟨142, 10, 6, 8, 48⟩,
  ⟨142, 128, 8, 8, 32⟩,
  ⟨142, 130, 6, 8, 48⟩,
  ⟨142, 132, 6, 8, 48⟩,
  ⟨142, 136, 6, 8, 48⟩,
  ⟨142, 138, 6, 8, 52⟩,
  ⟨143, 1, 6, 4, 36⟩,
  ⟨143, 2, 6, 6, 36⟩,
  ⟨143, 4, 6, 6, 36⟩,
  ⟨143, 5, 6, 6, 56⟩,
  ⟨143, 8, 6, 4, 36⟩,
  ⟨143, 9, 6, 6, 56⟩,
  ⟨143, 10, 6, 6, 56⟩,
  ⟨143, 128, 6, 6, 36⟩,
  ⟨143, 129, 6, 6, 56⟩,
  ⟨143, 130, 4, 8, 56⟩,
  ⟨143, 132, 4, 8, 56⟩,
  ⟨143, 133, 4, 8, 64⟩,
  ⟨143, 136, 6, 6, 56⟩,
  ⟨143, 137, 6, 8, 66⟩,
  ⟨143, 138, 4, 8, 64⟩,
  ⟨144, 16, 10, 8, 18⟩,
  ⟨144, 128, 8, 10, 18⟩,
  ⟨144, 144, 0, 10, 20⟩]

theorem erdos1011PriceN41FreshS8L5Range141Keys : erdos1011PriceN41FreshS8L5Range141Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range141Domain 141 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range141Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range141Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range141 {R J : Nat}
    (hR : 141 ≤ R ∧ R < 145) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range141Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range141Keys erdos1011PriceN41FreshS8L5Range141Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range141

end ProofLab.Erdos1011N41
