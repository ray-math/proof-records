import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range183Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 4, 4, 32⟩,
  ⟨183, 2, 4, 4, 32⟩,
  ⟨183, 4, 4, 2, 32⟩,
  ⟨183, 5, 4, 4, 50⟩,
  ⟨183, 16, 4, 2, 32⟩,
  ⟨183, 18, 4, 4, 50⟩,
  ⟨183, 20, 4, 4, 50⟩,
  ⟨183, 32, 4, 4, 32⟩,
  ⟨183, 33, 4, 6, 50⟩,
  ⟨183, 34, 4, 6, 50⟩,
  ⟨183, 36, 4, 4, 50⟩,
  ⟨183, 37, 4, 6, 62⟩,
  ⟨183, 48, 4, 4, 50⟩,
  ⟨183, 50, 4, 6, 62⟩,
  ⟨183, 52, 4, 6, 62⟩,
  ⟨183, 128, 4, 4, 32⟩,
  ⟨183, 129, 4, 6, 50⟩,
  ⟨183, 130, 4, 6, 50⟩,
  ⟨183, 132, 4, 4, 50⟩,
  ⟨183, 133, 4, 6, 62⟩,
  ⟨183, 144, 4, 4, 50⟩,
  ⟨183, 146, 4, 6, 62⟩,
  ⟨183, 148, 4, 6, 62⟩,
  ⟨183, 160, 4, 6, 50⟩,
  ⟨183, 161, 2, 8, 60⟩,
  ⟨183, 162, 2, 8, 60⟩,
  ⟨183, 164, 3, 7, 61⟩,
  ⟨183, 165, 2, 8, 64⟩,
  ⟨183, 176, 3, 7, 61⟩,
  ⟨183, 178, 2, 8, 64⟩,
  ⟨183, 180, 2, 8, 66⟩]

theorem erdos1011PriceN41FreshS8L5Range183Keys : erdos1011PriceN41FreshS8L5Range183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range183Domain 183 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range183Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 184) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range183Keys erdos1011PriceN41FreshS8L5Range183Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range183

end ProofLab.Erdos1011N41
