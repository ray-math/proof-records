import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range59Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range59Table : List Erdos1011PriceWitness := [
  ⟨59, 1, 6, 4, 32⟩,
  ⟨59, 2, 6, 4, 32⟩,
  ⟨59, 8, 6, 4, 32⟩,
  ⟨59, 9, 4, 6, 50⟩,
  ⟨59, 10, 4, 6, 52⟩,
  ⟨59, 16, 4, 6, 32⟩,
  ⟨59, 17, 4, 6, 46⟩,
  ⟨59, 18, 4, 6, 46⟩,
  ⟨59, 32, 6, 4, 32⟩,
  ⟨59, 33, 4, 6, 52⟩,
  ⟨59, 34, 4, 6, 50⟩,
  ⟨59, 40, 4, 6, 50⟩,
  ⟨59, 41, 4, 6, 58⟩,
  ⟨59, 42, 4, 6, 58⟩,
  ⟨60, 4, 6, 6, 28⟩,
  ⟨60, 8, 6, 6, 28⟩,
  ⟨60, 16, 6, 6, 28⟩,
  ⟨60, 20, 6, 8, 42⟩,
  ⟨60, 32, 6, 6, 28⟩,
  ⟨60, 36, 6, 6, 42⟩,
  ⟨60, 40, 6, 8, 42⟩,
  ⟨61, 1, 6, 2, 32⟩,
  ⟨61, 4, 6, 4, 34⟩,
  ⟨61, 5, 6, 4, 52⟩,
  ⟨61, 8, 6, 6, 34⟩,
  ⟨61, 9, 4, 6, 52⟩,
  ⟨61, 16, 6, 6, 34⟩,
  ⟨61, 17, 4, 6, 52⟩,
  ⟨61, 20, 4, 6, 52⟩,
  ⟨61, 21, 4, 6, 60⟩,
  ⟨61, 32, 6, 4, 34⟩,
  ⟨61, 33, 6, 4, 52⟩,
  ⟨61, 36, 6, 6, 52⟩,
  ⟨61, 37, 6, 6, 60⟩,
  ⟨61, 40, 4, 6, 52⟩,
  ⟨61, 41, 4, 6, 60⟩]

theorem erdos1011PriceN41FreshS8L7Range59Keys : erdos1011PriceN41FreshS8L7Range59Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range59Domain 59 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range59Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range59Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range59 {R J : Nat}
    (hR : 59 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range59Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range59Keys erdos1011PriceN41FreshS8L7Range59Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range59

end ProofLab.Erdos1011N41
