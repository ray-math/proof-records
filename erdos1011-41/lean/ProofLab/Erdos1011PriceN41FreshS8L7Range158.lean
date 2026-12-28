import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range158Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range158Table : List Erdos1011PriceWitness := [
  ⟨158, 2, 4, 4, 26⟩,
  ⟨158, 4, 4, 4, 26⟩,
  ⟨158, 8, 4, 4, 26⟩,
  ⟨158, 10, 4, 6, 40⟩,
  ⟨158, 16, 4, 4, 26⟩,
  ⟨158, 18, 4, 4, 40⟩,
  ⟨158, 20, 4, 6, 40⟩,
  ⟨158, 128, 4, 4, 26⟩,
  ⟨158, 130, 4, 6, 40⟩,
  ⟨158, 132, 4, 6, 40⟩,
  ⟨158, 136, 4, 6, 40⟩,
  ⟨158, 138, 3, 6, 50⟩,
  ⟨158, 144, 4, 6, 40⟩,
  ⟨158, 146, 4, 6, 48⟩,
  ⟨158, 148, 3, 6, 50⟩,
  ⟨159, 1, 4, 2, 24⟩,
  ⟨159, 2, 4, 4, 24⟩,
  ⟨159, 4, 4, 4, 24⟩,
  ⟨159, 5, 3, 4, 42⟩,
  ⟨159, 8, 4, 4, 24⟩,
  ⟨159, 9, 3, 4, 42⟩,
  ⟨159, 10, 3, 5, 42⟩,
  ⟨159, 16, 4, 2, 24⟩,
  ⟨159, 17, 3, 4, 40⟩,
  ⟨159, 18, 3, 4, 42⟩,
  ⟨159, 20, 3, 4, 42⟩,
  ⟨159, 21, 3, 5, 51⟩,
  ⟨159, 128, 4, 4, 24⟩,
  ⟨159, 129, 3, 5, 42⟩,
  ⟨159, 130, 3, 5, 42⟩,
  ⟨159, 132, 3, 5, 42⟩,
  ⟨159, 133, 3, 6, 52⟩,
  ⟨159, 136, 3, 5, 42⟩,
  ⟨159, 137, 2, 6, 52⟩,
  ⟨159, 138, 2, 6, 52⟩,
  ⟨159, 144, 3, 5, 42⟩,
  ⟨159, 145, 3, 5, 51⟩,
  ⟨159, 146, 2, 6, 52⟩,
  ⟨159, 148, 3, 6, 52⟩,
  ⟨159, 149, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range158Keys : erdos1011PriceN41FreshS8L7Range158Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range158Domain 158 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range158Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range158Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range158 {R J : Nat}
    (hR : 158 ≤ R ∧ R < 160) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range158Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range158Keys erdos1011PriceN41FreshS8L7Range158Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range158

end ProofLab.Erdos1011N41
