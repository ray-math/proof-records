import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range244Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range244Table : List Erdos1011PriceWitness := [
  ⟨244, 4, 6, 2, 28⟩,
  ⟨244, 16, 6, 2, 28⟩,
  ⟨244, 20, 4, 4, 44⟩,
  ⟨244, 32, 4, 6, 30⟩,
  ⟨244, 36, 4, 6, 44⟩,
  ⟨244, 48, 4, 6, 44⟩,
  ⟨244, 52, 4, 6, 50⟩,
  ⟨244, 64, 4, 6, 30⟩,
  ⟨244, 68, 4, 6, 44⟩,
  ⟨244, 80, 4, 6, 44⟩,
  ⟨244, 84, 4, 6, 50⟩,
  ⟨244, 96, 4, 6, 44⟩,
  ⟨244, 100, 3, 7, 52⟩,
  ⟨244, 112, 3, 7, 52⟩,
  ⟨244, 116, 4, 8, 52⟩,
  ⟨244, 128, 4, 6, 30⟩,
  ⟨244, 132, 4, 6, 44⟩,
  ⟨244, 144, 4, 6, 44⟩,
  ⟨244, 148, 4, 6, 50⟩,
  ⟨244, 160, 4, 6, 44⟩,
  ⟨244, 164, 3, 7, 52⟩,
  ⟨244, 176, 3, 7, 52⟩,
  ⟨244, 180, 4, 8, 52⟩,
  ⟨244, 192, 4, 6, 44⟩,
  ⟨244, 196, 3, 7, 52⟩,
  ⟨244, 208, 3, 7, 52⟩,
  ⟨244, 212, 4, 8, 52⟩,
  ⟨244, 224, 2, 8, 44⟩,
  ⟨244, 228, 0, 10, 46⟩,
  ⟨244, 240, 0, 10, 46⟩,
  ⟨244, 244, 0, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range244Keys : erdos1011PriceN41FreshS8L5Range244Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range244Domain 244 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range244Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range244Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range244 {R J : Nat}
    (hR : 244 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range244Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range244Keys erdos1011PriceN41FreshS8L5Range244Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range244

end ProofLab.Erdos1011N41
