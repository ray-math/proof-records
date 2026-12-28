import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range233Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range233Table : List Erdos1011PriceWitness := [
  ⟨233, 1, 6, 2, 28⟩,
  ⟨233, 8, 6, 2, 28⟩,
  ⟨233, 9, 4, 4, 44⟩,
  ⟨233, 32, 4, 6, 30⟩,
  ⟨233, 33, 4, 6, 44⟩,
  ⟨233, 40, 4, 6, 44⟩,
  ⟨233, 41, 4, 6, 50⟩,
  ⟨233, 64, 4, 6, 30⟩,
  ⟨233, 65, 4, 6, 44⟩,
  ⟨233, 72, 4, 6, 44⟩,
  ⟨233, 73, 4, 6, 50⟩,
  ⟨233, 96, 4, 6, 44⟩,
  ⟨233, 97, 3, 7, 52⟩,
  ⟨233, 104, 3, 7, 52⟩,
  ⟨233, 105, 4, 8, 52⟩,
  ⟨233, 128, 4, 6, 30⟩,
  ⟨233, 129, 4, 6, 44⟩,
  ⟨233, 136, 4, 6, 44⟩,
  ⟨233, 137, 4, 6, 50⟩,
  ⟨233, 160, 4, 6, 44⟩,
  ⟨233, 161, 3, 7, 52⟩,
  ⟨233, 168, 3, 7, 52⟩,
  ⟨233, 169, 4, 8, 52⟩,
  ⟨233, 192, 4, 6, 44⟩,
  ⟨233, 193, 3, 7, 52⟩,
  ⟨233, 200, 3, 7, 52⟩,
  ⟨233, 201, 4, 8, 52⟩,
  ⟨233, 224, 2, 8, 44⟩,
  ⟨233, 225, 0, 10, 46⟩,
  ⟨233, 232, 0, 10, 46⟩,
  ⟨233, 233, 0, 8, 50⟩]

theorem erdos1011PriceN41FreshS8L5Range233Keys : erdos1011PriceN41FreshS8L5Range233Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range233Domain 233 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range233Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range233Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range233 {R J : Nat}
    (hR : 233 ≤ R ∧ R < 234) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range233Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range233Keys erdos1011PriceN41FreshS8L5Range233Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range233

end ProofLab.Erdos1011N41
