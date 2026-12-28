import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range119Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range119Table : List Erdos1011PriceWitness := [
  ⟨119, 1, 4, 4, 32⟩,
  ⟨119, 2, 4, 4, 32⟩,
  ⟨119, 4, 4, 2, 32⟩,
  ⟨119, 5, 4, 4, 50⟩,
  ⟨119, 16, 4, 2, 32⟩,
  ⟨119, 18, 4, 4, 50⟩,
  ⟨119, 20, 4, 4, 50⟩,
  ⟨119, 32, 4, 4, 32⟩,
  ⟨119, 33, 4, 6, 50⟩,
  ⟨119, 34, 4, 6, 50⟩,
  ⟨119, 36, 4, 4, 50⟩,
  ⟨119, 37, 4, 6, 62⟩,
  ⟨119, 48, 4, 4, 50⟩,
  ⟨119, 50, 4, 6, 62⟩,
  ⟨119, 52, 4, 6, 62⟩,
  ⟨119, 64, 4, 4, 32⟩,
  ⟨119, 65, 4, 6, 50⟩,
  ⟨119, 66, 4, 6, 50⟩,
  ⟨119, 68, 4, 4, 50⟩,
  ⟨119, 69, 4, 6, 62⟩,
  ⟨119, 80, 4, 4, 50⟩,
  ⟨119, 82, 4, 6, 62⟩,
  ⟨119, 84, 4, 6, 62⟩,
  ⟨119, 96, 4, 6, 50⟩,
  ⟨119, 97, 2, 8, 60⟩,
  ⟨119, 98, 2, 8, 60⟩,
  ⟨119, 100, 3, 7, 61⟩,
  ⟨119, 101, 2, 8, 64⟩,
  ⟨119, 112, 3, 7, 61⟩,
  ⟨119, 114, 2, 8, 64⟩,
  ⟨119, 116, 2, 8, 66⟩]

theorem erdos1011PriceN41FreshS8L5Range119Keys : erdos1011PriceN41FreshS8L5Range119Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range119Domain 119 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range119Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range119Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range119 {R J : Nat}
    (hR : 119 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range119Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range119Keys erdos1011PriceN41FreshS8L5Range119Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range119

end ProofLab.Erdos1011N41
