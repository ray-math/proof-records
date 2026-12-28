import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range205Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range205Table : List Erdos1011PriceWitness := [
  ⟨205, 1, 4, 4, 28⟩,
  ⟨205, 4, 4, 4, 28⟩,
  ⟨205, 5, 4, 4, 44⟩,
  ⟨205, 8, 4, 4, 28⟩,
  ⟨205, 9, 4, 4, 42⟩,
  ⟨205, 64, 4, 4, 28⟩,
  ⟨205, 68, 4, 4, 42⟩,
  ⟨205, 72, 4, 6, 40⟩,
  ⟨205, 128, 4, 6, 26⟩,
  ⟨205, 129, 4, 6, 40⟩,
  ⟨205, 132, 4, 6, 40⟩,
  ⟨205, 133, 3, 6, 50⟩,
  ⟨205, 136, 4, 6, 40⟩,
  ⟨205, 137, 3, 6, 47⟩,
  ⟨205, 192, 4, 6, 40⟩,
  ⟨205, 196, 3, 6, 47⟩,
  ⟨205, 200, 3, 6, 46⟩,
  ⟨206, 2, 6, 4, 28⟩,
  ⟨206, 4, 4, 6, 28⟩,
  ⟨206, 8, 4, 4, 30⟩,
  ⟨206, 10, 4, 4, 44⟩,
  ⟨206, 64, 6, 2, 28⟩,
  ⟨206, 66, 4, 4, 44⟩,
  ⟨206, 68, 4, 6, 42⟩,
  ⟨206, 72, 4, 4, 42⟩,
  ⟨206, 74, 4, 6, 50⟩,
  ⟨206, 128, 4, 6, 28⟩,
  ⟨206, 130, 4, 6, 42⟩,
  ⟨206, 132, 3, 6, 42⟩,
  ⟨206, 136, 4, 6, 42⟩,
  ⟨206, 138, 3, 6, 50⟩,
  ⟨206, 192, 4, 6, 42⟩,
  ⟨206, 194, 4, 6, 50⟩,
  ⟨206, 196, 3, 6, 49⟩,
  ⟨206, 200, 4, 6, 48⟩,
  ⟨206, 202, 4, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range205Keys : erdos1011PriceN41FreshS8L7Range205Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range205Domain 205 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range205Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range205Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range205 {R J : Nat}
    (hR : 205 ≤ R ∧ R < 207) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range205Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range205Keys erdos1011PriceN41FreshS8L7Range205Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range205

end ProofLab.Erdos1011N41
