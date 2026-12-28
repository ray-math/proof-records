import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range111Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range111Table : List Erdos1011PriceWitness := [
  ⟨111, 1, 4, 2, 32⟩,
  ⟨111, 2, 4, 4, 32⟩,
  ⟨111, 4, 4, 4, 32⟩,
  ⟨111, 5, 4, 4, 50⟩,
  ⟨111, 8, 4, 2, 32⟩,
  ⟨111, 9, 4, 4, 50⟩,
  ⟨111, 10, 4, 4, 50⟩,
  ⟨111, 32, 4, 4, 32⟩,
  ⟨111, 33, 4, 4, 50⟩,
  ⟨111, 34, 4, 6, 50⟩,
  ⟨111, 36, 4, 6, 50⟩,
  ⟨111, 37, 4, 6, 62⟩,
  ⟨111, 40, 4, 4, 50⟩,
  ⟨111, 41, 4, 6, 62⟩,
  ⟨111, 42, 4, 6, 62⟩,
  ⟨111, 64, 4, 4, 32⟩,
  ⟨111, 65, 4, 4, 50⟩,
  ⟨111, 66, 4, 6, 50⟩,
  ⟨111, 68, 4, 6, 50⟩,
  ⟨111, 69, 4, 6, 62⟩,
  ⟨111, 72, 4, 4, 50⟩,
  ⟨111, 73, 4, 6, 62⟩,
  ⟨111, 74, 4, 6, 62⟩,
  ⟨111, 96, 4, 6, 50⟩,
  ⟨111, 97, 3, 7, 61⟩,
  ⟨111, 98, 2, 8, 60⟩,
  ⟨111, 100, 2, 8, 60⟩,
  ⟨111, 101, 2, 8, 64⟩,
  ⟨111, 104, 3, 7, 61⟩,
  ⟨111, 105, 2, 8, 66⟩,
  ⟨111, 106, 2, 8, 64⟩,
  ⟨112, 16, 8, 6, 22⟩,
  ⟨112, 32, 8, 8, 24⟩,
  ⟨112, 48, 8, 8, 32⟩,
  ⟨112, 64, 8, 8, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨112, 96, 4, 10, 32⟩,
  ⟨112, 112, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range111Keys : erdos1011PriceN41FreshS8L5Range111Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range111Domain 111 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range111Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range111Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range111 {R J : Nat}
    (hR : 111 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range111Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range111Keys erdos1011PriceN41FreshS8L5Range111Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range111

end ProofLab.Erdos1011N41
