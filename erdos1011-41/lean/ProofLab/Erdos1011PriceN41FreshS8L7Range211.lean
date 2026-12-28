import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range211Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range211Table : List Erdos1011PriceWitness := [
  ⟨211, 1, 4, 6, 28⟩,
  ⟨211, 2, 4, 4, 30⟩,
  ⟨211, 16, 6, 2, 28⟩,
  ⟨211, 17, 4, 6, 42⟩,
  ⟨211, 18, 4, 4, 42⟩,
  ⟨211, 64, 6, 4, 28⟩,
  ⟨211, 66, 4, 4, 44⟩,
  ⟨211, 80, 4, 4, 44⟩,
  ⟨211, 82, 4, 6, 50⟩,
  ⟨211, 128, 4, 6, 28⟩,
  ⟨211, 129, 3, 6, 42⟩,
  ⟨211, 130, 4, 6, 42⟩,
  ⟨211, 144, 4, 6, 42⟩,
  ⟨211, 145, 3, 6, 49⟩,
  ⟨211, 146, 4, 6, 48⟩,
  ⟨211, 192, 4, 6, 42⟩,
  ⟨211, 194, 3, 6, 50⟩,
  ⟨211, 208, 4, 6, 50⟩,
  ⟨211, 210, 4, 6, 52⟩,
  ⟨212, 4, 6, 4, 28⟩,
  ⟨212, 16, 6, 4, 26⟩,
  ⟨212, 20, 6, 4, 40⟩,
  ⟨212, 64, 6, 4, 28⟩,
  ⟨212, 68, 6, 4, 40⟩,
  ⟨212, 80, 6, 4, 40⟩,
  ⟨212, 84, 6, 6, 40⟩,
  ⟨212, 128, 4, 8, 24⟩,
  ⟨212, 132, 4, 8, 34⟩,
  ⟨212, 144, 4, 6, 36⟩,
  ⟨212, 148, 2, 8, 38⟩,
  ⟨212, 192, 4, 8, 34⟩,
  ⟨212, 196, 0, 8, 34⟩,
  ⟨212, 208, 2, 8, 38⟩,
  ⟨212, 212, 0, 8, 32⟩]

theorem erdos1011PriceN41FreshS8L7Range211Keys : erdos1011PriceN41FreshS8L7Range211Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range211Domain 211 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range211Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range211Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range211 {R J : Nat}
    (hR : 211 ≤ R ∧ R < 213) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range211Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range211Keys erdos1011PriceN41FreshS8L7Range211Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range211

end ProofLab.Erdos1011N41
