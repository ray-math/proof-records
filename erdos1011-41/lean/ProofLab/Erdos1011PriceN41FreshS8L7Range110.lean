import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range110Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range110Table : List Erdos1011PriceWitness := [
  ⟨110, 2, 6, 4, 32⟩,
  ⟨110, 4, 4, 6, 32⟩,
  ⟨110, 8, 6, 4, 32⟩,
  ⟨110, 10, 4, 6, 50⟩,
  ⟨110, 32, 6, 4, 32⟩,
  ⟨110, 34, 4, 6, 50⟩,
  ⟨110, 36, 4, 6, 46⟩,
  ⟨110, 40, 4, 6, 52⟩,
  ⟨110, 42, 4, 6, 58⟩,
  ⟨110, 64, 6, 4, 32⟩,
  ⟨110, 66, 4, 6, 52⟩,
  ⟨110, 68, 4, 6, 46⟩,
  ⟨110, 72, 4, 6, 50⟩,
  ⟨110, 74, 4, 6, 58⟩,
  ⟨111, 1, 4, 4, 32⟩,
  ⟨111, 2, 4, 4, 32⟩,
  ⟨111, 4, 4, 4, 32⟩,
  ⟨111, 5, 4, 6, 50⟩,
  ⟨111, 8, 4, 2, 32⟩,
  ⟨111, 9, 4, 4, 50⟩,
  ⟨111, 10, 4, 4, 50⟩,
  ⟨111, 32, 4, 2, 32⟩,
  ⟨111, 33, 4, 4, 50⟩,
  ⟨111, 34, 4, 4, 50⟩,
  ⟨111, 36, 4, 4, 50⟩,
  ⟨111, 37, 3, 6, 62⟩,
  ⟨111, 40, 4, 4, 50⟩,
  ⟨111, 41, 4, 6, 62⟩,
  ⟨111, 42, 4, 6, 62⟩,
  ⟨111, 64, 4, 4, 32⟩,
  ⟨111, 66, 4, 6, 50⟩,
  ⟨111, 68, 3, 6, 50⟩,
  ⟨111, 72, 4, 4, 50⟩,
  ⟨111, 74, 3, 6, 62⟩,
  ⟨112, 16, 8, 6, 24⟩,
  ⟨112, 32, 6, 8, 24⟩,
  ⟨112, 64, 8, 6, 24⟩,
  ⟨112, 80, 8, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range110Keys : erdos1011PriceN41FreshS8L7Range110Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range110Domain 110 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range110Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range110Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range110 {R J : Nat}
    (hR : 110 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range110Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range110Keys erdos1011PriceN41FreshS8L7Range110Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range110

end ProofLab.Erdos1011N41
