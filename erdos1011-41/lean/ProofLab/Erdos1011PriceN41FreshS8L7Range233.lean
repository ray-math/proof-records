import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range233Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range233Table : List Erdos1011PriceWitness := [
  ⟨233, 1, 4, 4, 30⟩,
  ⟨233, 8, 6, 2, 28⟩,
  ⟨233, 9, 4, 4, 42⟩,
  ⟨233, 32, 6, 4, 28⟩,
  ⟨233, 33, 4, 4, 44⟩,
  ⟨233, 40, 4, 4, 44⟩,
  ⟨233, 41, 4, 6, 50⟩,
  ⟨233, 64, 4, 6, 28⟩,
  ⟨233, 72, 4, 6, 42⟩,
  ⟨233, 128, 4, 6, 28⟩,
  ⟨233, 129, 4, 6, 42⟩,
  ⟨233, 136, 4, 6, 42⟩,
  ⟨233, 137, 4, 6, 48⟩,
  ⟨233, 160, 4, 6, 42⟩,
  ⟨233, 161, 3, 6, 50⟩,
  ⟨233, 168, 4, 6, 50⟩,
  ⟨233, 169, 4, 6, 52⟩,
  ⟨233, 192, 3, 6, 42⟩,
  ⟨233, 200, 3, 6, 49⟩]

theorem erdos1011PriceN41FreshS8L7Range233Keys : erdos1011PriceN41FreshS8L7Range233Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range233Domain 233 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range233Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range233Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range233 {R J : Nat}
    (hR : 233 ≤ R ∧ R < 234) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range233Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range233Keys erdos1011PriceN41FreshS8L7Range233Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range233

end ProofLab.Erdos1011N41
