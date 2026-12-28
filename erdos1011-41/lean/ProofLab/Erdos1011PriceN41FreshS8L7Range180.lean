import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range180Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range180Table : List Erdos1011PriceWitness := [
  ⟨180, 4, 6, 4, 24⟩,
  ⟨180, 16, 6, 4, 26⟩,
  ⟨180, 20, 6, 6, 38⟩,
  ⟨180, 32, 6, 6, 26⟩,
  ⟨180, 36, 6, 6, 38⟩,
  ⟨180, 128, 4, 6, 26⟩,
  ⟨180, 132, 4, 6, 36⟩,
  ⟨180, 144, 4, 6, 36⟩,
  ⟨180, 148, 4, 8, 40⟩,
  ⟨180, 160, 4, 8, 34⟩,
  ⟨180, 164, 4, 8, 38⟩,
  ⟨181, 1, 6, 2, 30⟩,
  ⟨181, 4, 6, 2, 30⟩,
  ⟨181, 5, 4, 4, 46⟩,
  ⟨181, 16, 6, 4, 32⟩,
  ⟨181, 17, 4, 4, 46⟩,
  ⟨181, 20, 4, 4, 48⟩,
  ⟨181, 21, 4, 4, 54⟩,
  ⟨181, 32, 6, 4, 32⟩,
  ⟨181, 33, 4, 4, 48⟩,
  ⟨181, 36, 4, 4, 46⟩,
  ⟨181, 37, 4, 4, 54⟩,
  ⟨181, 128, 4, 6, 28⟩,
  ⟨181, 129, 4, 6, 42⟩,
  ⟨181, 132, 4, 6, 42⟩,
  ⟨181, 133, 2, 6, 48⟩,
  ⟨181, 144, 3, 6, 41⟩,
  ⟨181, 145, 2, 6, 44⟩,
  ⟨181, 148, 2, 6, 48⟩,
  ⟨181, 149, 0, 8, 48⟩,
  ⟨181, 160, 3, 6, 41⟩,
  ⟨181, 161, 2, 6, 48⟩,
  ⟨181, 164, 2, 6, 44⟩,
  ⟨181, 165, 0, 8, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range180Keys : erdos1011PriceN41FreshS8L7Range180Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range180Domain 180 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range180Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range180Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range180 {R J : Nat}
    (hR : 180 ≤ R ∧ R < 182) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range180Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range180Keys erdos1011PriceN41FreshS8L7Range180Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range180

end ProofLab.Erdos1011N41
