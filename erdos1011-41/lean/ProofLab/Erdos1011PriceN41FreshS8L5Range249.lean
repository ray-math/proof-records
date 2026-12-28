import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range249Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range249Table : List Erdos1011PriceWitness := [
  ⟨249, 1, 4, 2, 24⟩,
  ⟨249, 8, 4, 2, 24⟩,
  ⟨249, 9, 3, 4, 40⟩,
  ⟨249, 16, 4, 4, 24⟩,
  ⟨249, 32, 4, 4, 24⟩,
  ⟨249, 33, 3, 5, 42⟩,
  ⟨249, 40, 3, 5, 42⟩,
  ⟨249, 41, 3, 5, 51⟩,
  ⟨249, 48, 3, 5, 42⟩,
  ⟨249, 64, 4, 4, 24⟩,
  ⟨249, 65, 3, 5, 42⟩,
  ⟨249, 72, 3, 5, 42⟩,
  ⟨249, 73, 3, 5, 51⟩,
  ⟨249, 80, 3, 5, 42⟩,
  ⟨249, 96, 3, 5, 42⟩,
  ⟨249, 97, 3, 6, 53⟩,
  ⟨249, 104, 3, 6, 53⟩,
  ⟨249, 105, 3, 7, 59⟩,
  ⟨249, 112, 2, 8, 54⟩,
  ⟨249, 128, 4, 4, 24⟩,
  ⟨249, 129, 3, 5, 42⟩,
  ⟨249, 136, 3, 5, 42⟩,
  ⟨249, 137, 3, 5, 51⟩,
  ⟨249, 144, 3, 5, 42⟩,
  ⟨249, 160, 3, 5, 42⟩,
  ⟨249, 161, 3, 6, 53⟩,
  ⟨249, 168, 3, 6, 53⟩,
  ⟨249, 169, 3, 7, 59⟩,
  ⟨249, 176, 2, 8, 54⟩,
  ⟨249, 192, 3, 5, 42⟩,
  ⟨249, 193, 3, 6, 53⟩,
  ⟨249, 200, 3, 6, 53⟩,
  ⟨249, 201, 3, 7, 59⟩,
  ⟨249, 208, 2, 8, 54⟩,
  ⟨249, 224, 2, 8, 50⟩,
  ⟨249, 225, 0, 10, 56⟩,
  ⟨249, 232, 0, 10, 56⟩,
  ⟨249, 233, 0, 8, 60⟩,
  ⟨249, 240, 0, 10, 56⟩]

theorem erdos1011PriceN41FreshS8L5Range249Keys : erdos1011PriceN41FreshS8L5Range249Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range249Domain 249 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range249Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range249Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range249 {R J : Nat}
    (hR : 249 ≤ R ∧ R < 250) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range249Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range249Keys erdos1011PriceN41FreshS8L5Range249Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range249

end ProofLab.Erdos1011N41
