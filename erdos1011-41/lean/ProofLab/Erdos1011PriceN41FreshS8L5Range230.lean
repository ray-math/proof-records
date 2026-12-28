import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range230Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range230Table : List Erdos1011PriceWitness := [
  ⟨230, 2, 4, 4, 26⟩,
  ⟨230, 4, 4, 4, 26⟩,
  ⟨230, 32, 4, 4, 26⟩,
  ⟨230, 34, 4, 6, 40⟩,
  ⟨230, 36, 4, 6, 40⟩,
  ⟨230, 64, 4, 4, 26⟩,
  ⟨230, 66, 4, 6, 40⟩,
  ⟨230, 68, 4, 6, 40⟩,
  ⟨230, 96, 4, 6, 40⟩,
  ⟨230, 98, 3, 7, 50⟩,
  ⟨230, 100, 3, 7, 50⟩,
  ⟨230, 128, 4, 4, 26⟩,
  ⟨230, 130, 4, 6, 40⟩,
  ⟨230, 132, 4, 6, 40⟩,
  ⟨230, 160, 4, 6, 40⟩,
  ⟨230, 162, 3, 7, 50⟩,
  ⟨230, 164, 3, 7, 50⟩,
  ⟨230, 192, 4, 6, 40⟩,
  ⟨230, 194, 3, 7, 50⟩,
  ⟨230, 196, 3, 7, 50⟩,
  ⟨230, 224, 2, 8, 46⟩,
  ⟨230, 226, 0, 10, 50⟩,
  ⟨230, 228, 0, 10, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range230Keys : erdos1011PriceN41FreshS8L5Range230Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range230Domain 230 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range230Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range230Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range230 {R J : Nat}
    (hR : 230 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range230Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range230Keys erdos1011PriceN41FreshS8L5Range230Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range230

end ProofLab.Erdos1011N41
