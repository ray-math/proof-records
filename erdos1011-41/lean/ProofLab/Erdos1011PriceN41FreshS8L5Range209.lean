import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range209Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range209Table : List Erdos1011PriceWitness := [
  ⟨209, 1, 6, 6, 28⟩,
  ⟨209, 16, 6, 6, 28⟩,
  ⟨209, 64, 6, 6, 28⟩,
  ⟨209, 65, 6, 8, 42⟩,
  ⟨209, 80, 6, 8, 42⟩,
  ⟨209, 128, 6, 6, 28⟩,
  ⟨209, 129, 6, 8, 42⟩,
  ⟨209, 144, 6, 8, 42⟩,
  ⟨209, 192, 4, 8, 42⟩,
  ⟨209, 193, 4, 8, 46⟩,
  ⟨209, 208, 4, 8, 46⟩,
  ⟨210, 2, 8, 4, 30⟩,
  ⟨210, 16, 8, 4, 30⟩,
  ⟨210, 18, 6, 6, 44⟩,
  ⟨210, 64, 6, 8, 30⟩,
  ⟨210, 66, 6, 8, 44⟩,
  ⟨210, 80, 6, 8, 44⟩,
  ⟨210, 82, 6, 8, 46⟩,
  ⟨210, 128, 6, 8, 30⟩,
  ⟨210, 130, 6, 8, 44⟩,
  ⟨210, 144, 6, 8, 44⟩,
  ⟨210, 146, 6, 8, 46⟩,
  ⟨210, 192, 4, 8, 40⟩,
  ⟨210, 194, 2, 8, 44⟩,
  ⟨210, 208, 2, 8, 44⟩,
  ⟨210, 210, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range209Keys : erdos1011PriceN41FreshS8L5Range209Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range209Domain 209 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range209Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range209Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range209 {R J : Nat}
    (hR : 209 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range209Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range209Keys erdos1011PriceN41FreshS8L5Range209Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range209

end ProofLab.Erdos1011N41
