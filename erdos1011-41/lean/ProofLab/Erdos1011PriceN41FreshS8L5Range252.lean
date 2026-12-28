import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range252Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range252Table : List Erdos1011PriceWitness := [
  ⟨252, 4, 4, 2, 24⟩,
  ⟨252, 8, 4, 4, 24⟩,
  ⟨252, 16, 4, 2, 24⟩,
  ⟨252, 20, 3, 4, 40⟩,
  ⟨252, 32, 4, 4, 24⟩,
  ⟨252, 36, 3, 5, 42⟩,
  ⟨252, 40, 3, 5, 42⟩,
  ⟨252, 48, 3, 5, 42⟩,
  ⟨252, 52, 3, 5, 51⟩,
  ⟨252, 64, 4, 4, 24⟩,
  ⟨252, 68, 3, 5, 42⟩,
  ⟨252, 72, 3, 5, 42⟩,
  ⟨252, 80, 3, 5, 42⟩,
  ⟨252, 84, 3, 5, 51⟩,
  ⟨252, 96, 3, 5, 42⟩,
  ⟨252, 100, 3, 6, 53⟩,
  ⟨252, 104, 2, 8, 54⟩,
  ⟨252, 112, 3, 6, 53⟩,
  ⟨252, 116, 3, 7, 59⟩,
  ⟨252, 128, 4, 4, 24⟩,
  ⟨252, 132, 3, 5, 42⟩,
  ⟨252, 136, 3, 5, 42⟩,
  ⟨252, 144, 3, 5, 42⟩,
  ⟨252, 148, 3, 5, 51⟩,
  ⟨252, 160, 3, 5, 42⟩,
  ⟨252, 164, 3, 6, 53⟩,
  ⟨252, 168, 2, 8, 54⟩,
  ⟨252, 176, 3, 6, 53⟩,
  ⟨252, 180, 3, 7, 59⟩,
  ⟨252, 192, 3, 5, 42⟩,
  ⟨252, 196, 3, 6, 53⟩,
  ⟨252, 200, 2, 8, 54⟩,
  ⟨252, 208, 3, 6, 53⟩,
  ⟨252, 212, 3, 7, 59⟩,
  ⟨252, 224, 2, 8, 50⟩,
  ⟨252, 228, 0, 10, 56⟩,
  ⟨252, 232, 0, 10, 56⟩,
  ⟨252, 240, 0, 10, 56⟩,
  ⟨252, 244, 0, 8, 60⟩]

theorem erdos1011PriceN41FreshS8L5Range252Keys : erdos1011PriceN41FreshS8L5Range252Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range252Domain 252 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range252Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range252Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range252 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range252Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range252Keys erdos1011PriceN41FreshS8L5Range252Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range252

end ProofLab.Erdos1011N41
