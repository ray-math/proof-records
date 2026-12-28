import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range125Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range125Table : List Erdos1011PriceWitness := [
  ⟨125, 1, 4, 2, 32⟩,
  ⟨125, 4, 4, 2, 32⟩,
  ⟨125, 5, 4, 4, 50⟩,
  ⟨125, 8, 4, 4, 32⟩,
  ⟨125, 9, 4, 4, 50⟩,
  ⟨125, 16, 4, 4, 32⟩,
  ⟨125, 20, 4, 4, 50⟩,
  ⟨125, 32, 4, 4, 32⟩,
  ⟨125, 33, 4, 4, 50⟩,
  ⟨125, 36, 4, 4, 50⟩,
  ⟨125, 37, 4, 6, 62⟩,
  ⟨125, 40, 4, 6, 50⟩,
  ⟨125, 41, 4, 6, 62⟩,
  ⟨125, 48, 4, 6, 50⟩,
  ⟨125, 52, 4, 6, 62⟩,
  ⟨125, 64, 4, 4, 32⟩,
  ⟨125, 65, 4, 4, 50⟩,
  ⟨125, 68, 4, 4, 50⟩,
  ⟨125, 69, 4, 6, 62⟩,
  ⟨125, 72, 4, 6, 50⟩,
  ⟨125, 73, 4, 6, 62⟩,
  ⟨125, 80, 4, 6, 50⟩,
  ⟨125, 84, 4, 6, 62⟩,
  ⟨125, 96, 4, 6, 50⟩,
  ⟨125, 97, 3, 7, 61⟩,
  ⟨125, 100, 3, 7, 61⟩,
  ⟨125, 101, 2, 8, 66⟩,
  ⟨125, 104, 2, 8, 60⟩,
  ⟨125, 105, 2, 8, 64⟩,
  ⟨125, 112, 2, 8, 60⟩,
  ⟨125, 116, 2, 8, 64⟩]

theorem erdos1011PriceN41FreshS8L5Range125Keys : erdos1011PriceN41FreshS8L5Range125Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range125Domain 125 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range125Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range125Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range125 {R J : Nat}
    (hR : 125 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range125Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range125Keys erdos1011PriceN41FreshS8L5Range125Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range125

end ProofLab.Erdos1011N41
