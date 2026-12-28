import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range203Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range203Table : List Erdos1011PriceWitness := [
  ⟨203, 1, 6, 4, 34⟩,
  ⟨203, 2, 6, 4, 34⟩,
  ⟨203, 8, 6, 2, 32⟩,
  ⟨203, 9, 6, 4, 52⟩,
  ⟨203, 10, 6, 4, 52⟩,
  ⟨203, 64, 6, 6, 34⟩,
  ⟨203, 65, 4, 6, 52⟩,
  ⟨203, 66, 4, 6, 52⟩,
  ⟨203, 72, 4, 6, 52⟩,
  ⟨203, 73, 4, 6, 60⟩,
  ⟨203, 74, 4, 6, 60⟩,
  ⟨203, 128, 6, 6, 34⟩,
  ⟨203, 129, 4, 6, 52⟩,
  ⟨203, 130, 4, 6, 52⟩,
  ⟨203, 136, 4, 6, 52⟩,
  ⟨203, 137, 4, 6, 60⟩,
  ⟨203, 138, 4, 6, 60⟩,
  ⟨203, 192, 4, 8, 46⟩,
  ⟨203, 193, 2, 8, 52⟩,
  ⟨203, 194, 2, 8, 52⟩,
  ⟨203, 200, 2, 8, 54⟩,
  ⟨203, 201, 2, 8, 54⟩,
  ⟨203, 202, 2, 8, 54⟩,
  ⟨204, 4, 6, 6, 28⟩,
  ⟨204, 8, 6, 6, 28⟩,
  ⟨204, 64, 6, 6, 28⟩,
  ⟨204, 68, 6, 8, 42⟩,
  ⟨204, 72, 6, 8, 42⟩,
  ⟨204, 128, 6, 6, 28⟩,
  ⟨204, 132, 6, 8, 42⟩,
  ⟨204, 136, 6, 8, 42⟩,
  ⟨204, 192, 4, 8, 42⟩,
  ⟨204, 196, 4, 8, 46⟩,
  ⟨204, 200, 4, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L5Range203Keys : erdos1011PriceN41FreshS8L5Range203Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range203Domain 203 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range203Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range203Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range203 {R J : Nat}
    (hR : 203 ≤ R ∧ R < 205) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range203Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range203Keys erdos1011PriceN41FreshS8L5Range203Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range203

end ProofLab.Erdos1011N41
