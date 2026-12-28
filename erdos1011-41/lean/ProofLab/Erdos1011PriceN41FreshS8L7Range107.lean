import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range107Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range107Table : List Erdos1011PriceWitness := [
  ⟨107, 1, 6, 6, 34⟩,
  ⟨107, 2, 6, 4, 34⟩,
  ⟨107, 8, 6, 2, 32⟩,
  ⟨107, 9, 4, 6, 52⟩,
  ⟨107, 10, 6, 4, 52⟩,
  ⟨107, 32, 6, 4, 34⟩,
  ⟨107, 33, 4, 6, 52⟩,
  ⟨107, 34, 6, 6, 52⟩,
  ⟨107, 40, 6, 4, 52⟩,
  ⟨107, 41, 4, 6, 60⟩,
  ⟨107, 42, 6, 6, 60⟩,
  ⟨107, 64, 6, 6, 34⟩,
  ⟨107, 66, 4, 6, 52⟩,
  ⟨107, 72, 4, 6, 52⟩,
  ⟨107, 74, 4, 6, 60⟩,
  ⟨108, 4, 6, 6, 28⟩,
  ⟨108, 8, 6, 6, 28⟩,
  ⟨108, 32, 6, 6, 28⟩,
  ⟨108, 36, 6, 6, 42⟩,
  ⟨108, 40, 6, 6, 44⟩,
  ⟨108, 64, 6, 6, 28⟩,
  ⟨108, 68, 4, 8, 40⟩,
  ⟨108, 72, 6, 6, 42⟩,
  ⟨109, 1, 6, 4, 32⟩,
  ⟨109, 4, 6, 4, 32⟩,
  ⟨109, 5, 4, 6, 52⟩,
  ⟨109, 8, 6, 4, 32⟩,
  ⟨109, 9, 4, 6, 50⟩,
  ⟨109, 32, 6, 4, 32⟩,
  ⟨109, 33, 4, 6, 50⟩,
  ⟨109, 36, 4, 6, 50⟩,
  ⟨109, 37, 4, 6, 58⟩,
  ⟨109, 40, 4, 6, 52⟩,
  ⟨109, 41, 4, 6, 58⟩,
  ⟨109, 64, 4, 6, 32⟩,
  ⟨109, 68, 4, 6, 46⟩,
  ⟨109, 72, 4, 6, 46⟩]

theorem erdos1011PriceN41FreshS8L7Range107Keys : erdos1011PriceN41FreshS8L7Range107Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range107Domain 107 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range107Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range107Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range107 {R J : Nat}
    (hR : 107 ≤ R ∧ R < 110) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range107Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range107Keys erdos1011PriceN41FreshS8L7Range107Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range107

end ProofLab.Erdos1011N41
