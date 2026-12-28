import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range242Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range242Table : List Erdos1011PriceWitness := [
  ⟨242, 2, 6, 2, 28⟩,
  ⟨242, 16, 6, 2, 28⟩,
  ⟨242, 18, 4, 4, 44⟩,
  ⟨242, 32, 4, 6, 30⟩,
  ⟨242, 34, 4, 6, 44⟩,
  ⟨242, 48, 4, 6, 44⟩,
  ⟨242, 50, 4, 6, 50⟩,
  ⟨242, 64, 4, 6, 30⟩,
  ⟨242, 66, 4, 6, 44⟩,
  ⟨242, 80, 4, 6, 44⟩,
  ⟨242, 82, 4, 6, 50⟩,
  ⟨242, 96, 4, 6, 44⟩,
  ⟨242, 98, 3, 7, 52⟩,
  ⟨242, 112, 3, 7, 52⟩,
  ⟨242, 114, 4, 8, 52⟩,
  ⟨242, 128, 4, 6, 30⟩,
  ⟨242, 130, 4, 6, 44⟩,
  ⟨242, 144, 4, 6, 44⟩,
  ⟨242, 146, 4, 6, 50⟩,
  ⟨242, 160, 4, 6, 44⟩,
  ⟨242, 162, 3, 7, 52⟩,
  ⟨242, 176, 3, 7, 52⟩,
  ⟨242, 178, 4, 8, 52⟩,
  ⟨242, 192, 4, 6, 44⟩,
  ⟨242, 194, 3, 7, 52⟩,
  ⟨242, 208, 3, 7, 52⟩,
  ⟨242, 210, 4, 8, 52⟩,
  ⟨242, 224, 2, 8, 44⟩,
  ⟨242, 226, 0, 10, 46⟩,
  ⟨242, 240, 0, 10, 46⟩,
  ⟨242, 242, 0, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range242Keys : erdos1011PriceN41FreshS8L5Range242Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range242Domain 242 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range242Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range242Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range242 {R J : Nat}
    (hR : 242 ≤ R ∧ R < 243) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range242Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range242Keys erdos1011PriceN41FreshS8L5Range242Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range242

end ProofLab.Erdos1011N41
