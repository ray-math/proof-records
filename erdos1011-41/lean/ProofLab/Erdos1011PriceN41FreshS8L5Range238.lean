import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range238Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 4, 2, 24⟩,
  ⟨238, 4, 4, 4, 24⟩,
  ⟨238, 8, 4, 2, 24⟩,
  ⟨238, 10, 3, 4, 40⟩,
  ⟨238, 32, 4, 4, 24⟩,
  ⟨238, 34, 3, 5, 42⟩,
  ⟨238, 36, 3, 5, 42⟩,
  ⟨238, 40, 3, 5, 42⟩,
  ⟨238, 42, 3, 5, 51⟩,
  ⟨238, 64, 4, 4, 24⟩,
  ⟨238, 66, 3, 5, 42⟩,
  ⟨238, 68, 3, 5, 42⟩,
  ⟨238, 72, 3, 5, 42⟩,
  ⟨238, 74, 3, 5, 51⟩,
  ⟨238, 96, 3, 5, 42⟩,
  ⟨238, 98, 3, 6, 53⟩,
  ⟨238, 100, 2, 8, 54⟩,
  ⟨238, 104, 3, 6, 53⟩,
  ⟨238, 106, 3, 7, 59⟩,
  ⟨238, 128, 4, 4, 24⟩,
  ⟨238, 130, 3, 5, 42⟩,
  ⟨238, 132, 3, 5, 42⟩,
  ⟨238, 136, 3, 5, 42⟩,
  ⟨238, 138, 3, 5, 51⟩,
  ⟨238, 160, 3, 5, 42⟩,
  ⟨238, 162, 3, 6, 53⟩,
  ⟨238, 164, 2, 8, 54⟩,
  ⟨238, 168, 3, 6, 53⟩,
  ⟨238, 170, 3, 7, 59⟩,
  ⟨238, 192, 3, 5, 42⟩,
  ⟨238, 194, 3, 6, 53⟩,
  ⟨238, 196, 2, 8, 54⟩,
  ⟨238, 200, 3, 6, 53⟩,
  ⟨238, 202, 3, 7, 59⟩,
  ⟨238, 224, 2, 8, 50⟩,
  ⟨238, 226, 0, 10, 56⟩,
  ⟨238, 228, 0, 10, 56⟩,
  ⟨238, 232, 0, 10, 56⟩,
  ⟨238, 234, 0, 8, 60⟩]

theorem erdos1011PriceN41FreshS8L5Range238Keys : erdos1011PriceN41FreshS8L5Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range238Domain 238 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range238Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 239) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range238Keys erdos1011PriceN41FreshS8L5Range238Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range238

end ProofLab.Erdos1011N41
