import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range154Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range154Table : List Erdos1011PriceWitness := [
  ⟨154, 2, 8, 4, 32⟩,
  ⟨154, 8, 8, 6, 34⟩,
  ⟨154, 10, 8, 6, 50⟩,
  ⟨154, 16, 8, 6, 34⟩,
  ⟨154, 18, 8, 6, 50⟩,
  ⟨154, 128, 6, 8, 32⟩,
  ⟨154, 130, 6, 8, 46⟩,
  ⟨154, 136, 6, 8, 46⟩,
  ⟨154, 138, 6, 8, 50⟩,
  ⟨154, 144, 6, 8, 46⟩,
  ⟨154, 146, 6, 8, 50⟩,
  ⟨155, 1, 6, 6, 36⟩,
  ⟨155, 2, 6, 4, 36⟩,
  ⟨155, 8, 6, 4, 36⟩,
  ⟨155, 9, 6, 6, 56⟩,
  ⟨155, 10, 6, 6, 56⟩,
  ⟨155, 16, 6, 6, 36⟩,
  ⟨155, 18, 6, 6, 56⟩,
  ⟨155, 128, 6, 6, 36⟩,
  ⟨155, 129, 4, 8, 56⟩,
  ⟨155, 130, 6, 6, 56⟩,
  ⟨155, 136, 6, 6, 56⟩,
  ⟨155, 137, 4, 8, 64⟩,
  ⟨155, 138, 6, 8, 66⟩,
  ⟨155, 144, 4, 8, 56⟩,
  ⟨155, 146, 4, 8, 64⟩,
  ⟨156, 4, 8, 6, 32⟩,
  ⟨156, 8, 8, 8, 32⟩,
  ⟨156, 16, 8, 6, 32⟩,
  ⟨156, 20, 6, 8, 48⟩,
  ⟨156, 128, 8, 8, 32⟩,
  ⟨156, 132, 6, 8, 48⟩,
  ⟨156, 136, 6, 8, 48⟩,
  ⟨156, 144, 6, 8, 48⟩,
  ⟨156, 148, 6, 8, 52⟩]

theorem erdos1011PriceN41FreshS8L5Range154Keys : erdos1011PriceN41FreshS8L5Range154Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range154Domain 154 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range154Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range154Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range154 {R J : Nat}
    (hR : 154 ≤ R ∧ R < 157) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range154Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range154Keys erdos1011PriceN41FreshS8L5Range154Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range154

end ProofLab.Erdos1011N41
