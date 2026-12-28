import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range122Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range122Table : List Erdos1011PriceWitness := [
  ⟨122, 2, 6, 2, 32⟩,
  ⟨122, 8, 6, 4, 34⟩,
  ⟨122, 10, 6, 4, 52⟩,
  ⟨122, 16, 6, 4, 34⟩,
  ⟨122, 18, 6, 4, 52⟩,
  ⟨122, 32, 6, 6, 34⟩,
  ⟨122, 34, 4, 6, 52⟩,
  ⟨122, 40, 4, 6, 52⟩,
  ⟨122, 42, 4, 6, 60⟩,
  ⟨122, 48, 4, 6, 52⟩,
  ⟨122, 50, 4, 6, 60⟩,
  ⟨122, 64, 6, 6, 34⟩,
  ⟨122, 66, 4, 6, 52⟩,
  ⟨122, 72, 4, 6, 52⟩,
  ⟨122, 74, 4, 6, 60⟩,
  ⟨122, 80, 4, 6, 52⟩,
  ⟨122, 82, 4, 6, 60⟩,
  ⟨122, 96, 4, 8, 46⟩,
  ⟨122, 98, 2, 8, 54⟩,
  ⟨122, 104, 2, 8, 52⟩,
  ⟨122, 106, 2, 8, 54⟩,
  ⟨122, 112, 2, 8, 52⟩,
  ⟨122, 114, 2, 8, 54⟩]

theorem erdos1011PriceN41FreshS8L5Range122Keys : erdos1011PriceN41FreshS8L5Range122Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range122Domain 122 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range122Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range122Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range122 {R J : Nat}
    (hR : 122 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range122Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range122Keys erdos1011PriceN41FreshS8L5Range122Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range122

end ProofLab.Erdos1011N41
