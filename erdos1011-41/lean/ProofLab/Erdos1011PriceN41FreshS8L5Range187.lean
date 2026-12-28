import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range187Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range187Table : List Erdos1011PriceWitness := [
  ⟨187, 1, 4, 4, 32⟩,
  ⟨187, 2, 4, 2, 32⟩,
  ⟨187, 8, 4, 2, 32⟩,
  ⟨187, 9, 4, 4, 50⟩,
  ⟨187, 10, 4, 4, 50⟩,
  ⟨187, 16, 4, 4, 32⟩,
  ⟨187, 18, 4, 4, 50⟩,
  ⟨187, 32, 4, 4, 32⟩,
  ⟨187, 33, 4, 6, 50⟩,
  ⟨187, 34, 4, 4, 50⟩,
  ⟨187, 40, 4, 4, 50⟩,
  ⟨187, 41, 4, 6, 62⟩,
  ⟨187, 42, 4, 6, 62⟩,
  ⟨187, 48, 4, 6, 50⟩,
  ⟨187, 50, 4, 6, 62⟩,
  ⟨187, 128, 4, 4, 32⟩,
  ⟨187, 129, 4, 6, 50⟩,
  ⟨187, 130, 4, 4, 50⟩,
  ⟨187, 136, 4, 4, 50⟩,
  ⟨187, 137, 4, 6, 62⟩,
  ⟨187, 138, 4, 6, 62⟩,
  ⟨187, 144, 4, 6, 50⟩,
  ⟨187, 146, 4, 6, 62⟩,
  ⟨187, 160, 4, 6, 50⟩,
  ⟨187, 161, 2, 8, 60⟩,
  ⟨187, 162, 3, 7, 61⟩,
  ⟨187, 168, 3, 7, 61⟩,
  ⟨187, 169, 2, 8, 64⟩,
  ⟨187, 170, 2, 8, 66⟩,
  ⟨187, 176, 2, 8, 60⟩,
  ⟨187, 178, 2, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range187Keys : erdos1011PriceN41FreshS8L5Range187Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range187Domain 187 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range187Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range187Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range187 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 188) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range187Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range187Keys erdos1011PriceN41FreshS8L5Range187Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range187

end ProofLab.Erdos1011N41
