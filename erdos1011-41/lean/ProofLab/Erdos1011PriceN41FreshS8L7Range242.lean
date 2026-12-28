import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range242Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range242Table : List Erdos1011PriceWitness := [
  ⟨242, 2, 6, 2, 28⟩,
  ⟨242, 16, 4, 4, 30⟩,
  ⟨242, 18, 4, 4, 42⟩,
  ⟨242, 32, 4, 6, 28⟩,
  ⟨242, 34, 4, 6, 42⟩,
  ⟨242, 64, 6, 4, 28⟩,
  ⟨242, 66, 4, 4, 44⟩,
  ⟨242, 80, 4, 4, 44⟩,
  ⟨242, 82, 4, 6, 50⟩,
  ⟨242, 128, 4, 6, 28⟩,
  ⟨242, 130, 4, 6, 42⟩,
  ⟨242, 144, 4, 6, 42⟩,
  ⟨242, 146, 4, 6, 48⟩,
  ⟨242, 160, 3, 6, 42⟩,
  ⟨242, 162, 3, 6, 49⟩,
  ⟨242, 192, 4, 6, 42⟩,
  ⟨242, 194, 4, 6, 50⟩,
  ⟨242, 208, 3, 6, 50⟩,
  ⟨242, 210, 4, 6, 52⟩]

theorem erdos1011PriceN41FreshS8L7Range242Keys : erdos1011PriceN41FreshS8L7Range242Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range242Domain 242 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range242Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range242Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range242 {R J : Nat}
    (hR : 242 ≤ R ∧ R < 243) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range242Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range242Keys erdos1011PriceN41FreshS8L7Range242Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range242

end ProofLab.Erdos1011N41
