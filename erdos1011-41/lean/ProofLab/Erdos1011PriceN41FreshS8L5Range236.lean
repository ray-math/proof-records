import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range236Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range236Table : List Erdos1011PriceWitness := [
  ⟨236, 4, 4, 4, 26⟩,
  ⟨236, 8, 4, 4, 26⟩,
  ⟨236, 32, 4, 4, 26⟩,
  ⟨236, 36, 4, 6, 40⟩,
  ⟨236, 40, 4, 6, 40⟩,
  ⟨236, 64, 4, 4, 26⟩,
  ⟨236, 68, 4, 6, 40⟩,
  ⟨236, 72, 4, 6, 40⟩,
  ⟨236, 96, 4, 6, 40⟩,
  ⟨236, 100, 3, 7, 50⟩,
  ⟨236, 104, 3, 7, 50⟩,
  ⟨236, 128, 4, 4, 26⟩,
  ⟨236, 132, 4, 6, 40⟩,
  ⟨236, 136, 4, 6, 40⟩,
  ⟨236, 160, 4, 6, 40⟩,
  ⟨236, 164, 3, 7, 50⟩,
  ⟨236, 168, 3, 7, 50⟩,
  ⟨236, 192, 4, 6, 40⟩,
  ⟨236, 196, 3, 7, 50⟩,
  ⟨236, 200, 3, 7, 50⟩,
  ⟨236, 224, 2, 8, 46⟩,
  ⟨236, 228, 0, 10, 50⟩,
  ⟨236, 232, 0, 10, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range236Keys : erdos1011PriceN41FreshS8L5Range236Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range236Domain 236 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range236Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range236Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range236 {R J : Nat}
    (hR : 236 ≤ R ∧ R < 237) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range236Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range236Keys erdos1011PriceN41FreshS8L5Range236Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range236

end ProofLab.Erdos1011N41
