import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range219Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range219Table : List Erdos1011PriceWitness := [
  ⟨219, 1, 4, 4, 32⟩,
  ⟨219, 2, 4, 2, 32⟩,
  ⟨219, 8, 4, 2, 32⟩,
  ⟨219, 9, 4, 4, 50⟩,
  ⟨219, 10, 4, 4, 50⟩,
  ⟨219, 16, 4, 4, 32⟩,
  ⟨219, 18, 4, 4, 50⟩,
  ⟨219, 64, 4, 4, 32⟩,
  ⟨219, 65, 4, 6, 50⟩,
  ⟨219, 66, 4, 4, 50⟩,
  ⟨219, 72, 4, 4, 50⟩,
  ⟨219, 73, 4, 6, 62⟩,
  ⟨219, 74, 4, 6, 62⟩,
  ⟨219, 80, 4, 6, 50⟩,
  ⟨219, 82, 4, 6, 62⟩,
  ⟨219, 128, 4, 4, 32⟩,
  ⟨219, 129, 4, 6, 50⟩,
  ⟨219, 130, 4, 4, 50⟩,
  ⟨219, 136, 4, 4, 50⟩,
  ⟨219, 137, 4, 6, 62⟩,
  ⟨219, 138, 4, 6, 62⟩,
  ⟨219, 144, 4, 6, 50⟩,
  ⟨219, 146, 4, 6, 62⟩,
  ⟨219, 192, 4, 6, 50⟩,
  ⟨219, 193, 2, 8, 60⟩,
  ⟨219, 194, 3, 7, 61⟩,
  ⟨219, 200, 3, 7, 61⟩,
  ⟨219, 201, 2, 8, 64⟩,
  ⟨219, 202, 2, 8, 66⟩,
  ⟨219, 208, 2, 8, 60⟩,
  ⟨219, 210, 2, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range219Keys : erdos1011PriceN41FreshS8L5Range219Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range219Domain 219 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range219Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range219Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range219 {R J : Nat}
    (hR : 219 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range219Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range219Keys erdos1011PriceN41FreshS8L5Range219Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range219

end ProofLab.Erdos1011N41
