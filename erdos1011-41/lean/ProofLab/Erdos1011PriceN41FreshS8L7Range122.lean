import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range122Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range122Table : List Erdos1011PriceWitness := [
  ⟨122, 2, 6, 2, 32⟩,
  ⟨122, 8, 6, 4, 34⟩,
  ⟨122, 10, 6, 4, 52⟩,
  ⟨122, 16, 6, 6, 34⟩,
  ⟨122, 18, 4, 6, 52⟩,
  ⟨122, 32, 6, 6, 34⟩,
  ⟨122, 34, 4, 6, 52⟩,
  ⟨122, 40, 4, 6, 52⟩,
  ⟨122, 42, 4, 6, 60⟩,
  ⟨122, 64, 6, 4, 34⟩,
  ⟨122, 66, 6, 4, 52⟩,
  ⟨122, 72, 6, 6, 52⟩,
  ⟨122, 74, 6, 6, 60⟩,
  ⟨122, 80, 4, 6, 52⟩,
  ⟨122, 82, 4, 6, 60⟩,
  ⟨123, 1, 4, 4, 32⟩,
  ⟨123, 2, 4, 2, 32⟩,
  ⟨123, 8, 4, 2, 32⟩,
  ⟨123, 9, 4, 4, 50⟩,
  ⟨123, 10, 4, 4, 50⟩,
  ⟨123, 16, 4, 4, 32⟩,
  ⟨123, 17, 3, 6, 50⟩,
  ⟨123, 18, 4, 4, 50⟩,
  ⟨123, 32, 4, 4, 32⟩,
  ⟨123, 33, 4, 6, 50⟩,
  ⟨123, 34, 4, 4, 50⟩,
  ⟨123, 40, 4, 4, 50⟩,
  ⟨123, 41, 3, 6, 62⟩,
  ⟨123, 42, 4, 6, 62⟩,
  ⟨123, 64, 4, 4, 32⟩,
  ⟨123, 66, 4, 4, 50⟩,
  ⟨123, 72, 4, 4, 50⟩,
  ⟨123, 74, 4, 6, 62⟩,
  ⟨123, 80, 4, 6, 50⟩,
  ⟨123, 82, 3, 6, 62⟩]

theorem erdos1011PriceN41FreshS8L7Range122Keys : erdos1011PriceN41FreshS8L7Range122Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range122Domain 122 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range122Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range122Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range122 {R J : Nat}
    (hR : 122 ≤ R ∧ R < 124) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range122Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range122Keys erdos1011PriceN41FreshS8L7Range122Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range122

end ProofLab.Erdos1011N41
