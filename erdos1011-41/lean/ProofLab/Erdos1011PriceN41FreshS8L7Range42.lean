import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range42Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range42Table : List Erdos1011PriceWitness := [
  ⟨42, 2, 6, 6, 22⟩,
  ⟨42, 8, 6, 6, 22⟩,
  ⟨42, 10, 6, 6, 30⟩,
  ⟨42, 32, 6, 6, 22⟩,
  ⟨42, 34, 4, 6, 28⟩,
  ⟨42, 40, 6, 6, 30⟩,
  ⟨42, 42, 0, 8, 24⟩,
  ⟨43, 1, 6, 6, 28⟩,
  ⟨43, 2, 6, 6, 28⟩,
  ⟨43, 8, 6, 4, 28⟩,
  ⟨43, 9, 6, 6, 40⟩,
  ⟨43, 10, 6, 6, 42⟩,
  ⟨43, 32, 6, 4, 28⟩,
  ⟨43, 33, 6, 6, 42⟩,
  ⟨43, 34, 6, 6, 40⟩,
  ⟨43, 40, 6, 6, 40⟩,
  ⟨43, 41, 6, 6, 44⟩,
  ⟨43, 42, 6, 6, 44⟩,
  ⟨44, 4, 6, 8, 22⟩,
  ⟨44, 8, 6, 6, 24⟩,
  ⟨44, 32, 8, 6, 22⟩,
  ⟨44, 36, 6, 8, 30⟩,
  ⟨44, 40, 6, 8, 32⟩,
  ⟨45, 1, 6, 4, 28⟩,
  ⟨45, 4, 6, 6, 28⟩,
  ⟨45, 5, 6, 6, 42⟩,
  ⟨45, 8, 6, 6, 28⟩,
  ⟨45, 9, 6, 6, 40⟩,
  ⟨45, 32, 6, 4, 28⟩,
  ⟨45, 33, 6, 6, 40⟩,
  ⟨45, 36, 6, 6, 40⟩,
  ⟨45, 37, 6, 6, 44⟩,
  ⟨45, 40, 6, 6, 42⟩,
  ⟨45, 41, 6, 6, 44⟩]

theorem erdos1011PriceN41FreshS8L7Range42Keys : erdos1011PriceN41FreshS8L7Range42Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range42Domain 42 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range42Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range42Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range42 {R J : Nat}
    (hR : 42 ≤ R ∧ R < 46) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range42Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range42Keys erdos1011PriceN41FreshS8L7Range42Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range42

end ProofLab.Erdos1011N41
