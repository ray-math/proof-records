import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range248Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range248Table : List Erdos1011PriceWitness := [
  ⟨248, 8, 4, 4, 26⟩,
  ⟨248, 16, 4, 4, 26⟩,
  ⟨248, 32, 4, 4, 26⟩,
  ⟨248, 40, 4, 6, 40⟩,
  ⟨248, 48, 4, 6, 40⟩,
  ⟨248, 64, 4, 4, 26⟩,
  ⟨248, 72, 4, 6, 40⟩,
  ⟨248, 80, 4, 6, 40⟩,
  ⟨248, 96, 4, 6, 40⟩,
  ⟨248, 104, 3, 7, 50⟩,
  ⟨248, 112, 3, 7, 50⟩,
  ⟨248, 128, 4, 4, 26⟩,
  ⟨248, 136, 4, 6, 40⟩,
  ⟨248, 144, 4, 6, 40⟩,
  ⟨248, 160, 4, 6, 40⟩,
  ⟨248, 168, 3, 7, 50⟩,
  ⟨248, 176, 3, 7, 50⟩,
  ⟨248, 192, 4, 6, 40⟩,
  ⟨248, 200, 3, 7, 50⟩,
  ⟨248, 208, 3, 7, 50⟩,
  ⟨248, 224, 2, 8, 46⟩,
  ⟨248, 232, 0, 10, 50⟩,
  ⟨248, 240, 0, 10, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range248Keys : erdos1011PriceN41FreshS8L5Range248Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range248Domain 248 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range248Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range248Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range248 {R J : Nat}
    (hR : 248 ≤ R ∧ R < 249) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range248Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range248Keys erdos1011PriceN41FreshS8L5Range248Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range248

end ProofLab.Erdos1011N41
