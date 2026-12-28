import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range171Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 6, 4, 32⟩,
  ⟨171, 2, 6, 4, 32⟩,
  ⟨171, 8, 6, 2, 30⟩,
  ⟨171, 9, 4, 4, 46⟩,
  ⟨171, 10, 4, 4, 48⟩,
  ⟨171, 32, 6, 2, 30⟩,
  ⟨171, 33, 4, 4, 48⟩,
  ⟨171, 34, 4, 4, 46⟩,
  ⟨171, 40, 4, 4, 46⟩,
  ⟨171, 41, 4, 4, 54⟩,
  ⟨171, 42, 4, 4, 54⟩,
  ⟨171, 128, 4, 6, 28⟩,
  ⟨171, 129, 3, 6, 41⟩,
  ⟨171, 130, 3, 6, 41⟩,
  ⟨171, 136, 4, 6, 42⟩,
  ⟨171, 137, 2, 6, 44⟩,
  ⟨171, 138, 2, 6, 48⟩,
  ⟨171, 160, 4, 6, 42⟩,
  ⟨171, 161, 2, 6, 48⟩,
  ⟨171, 162, 2, 6, 44⟩,
  ⟨171, 168, 2, 6, 48⟩,
  ⟨171, 169, 0, 8, 48⟩,
  ⟨171, 170, 0, 8, 48⟩,
  ⟨172, 4, 6, 6, 26⟩,
  ⟨172, 8, 6, 4, 26⟩,
  ⟨172, 32, 6, 4, 24⟩,
  ⟨172, 36, 6, 6, 38⟩,
  ⟨172, 40, 6, 6, 38⟩,
  ⟨172, 128, 4, 6, 26⟩,
  ⟨172, 132, 4, 8, 34⟩,
  ⟨172, 136, 4, 6, 36⟩,
  ⟨172, 160, 4, 6, 36⟩,
  ⟨172, 164, 4, 8, 38⟩,
  ⟨172, 168, 4, 8, 40⟩]

theorem erdos1011PriceN41FreshS8L7Range171Keys : erdos1011PriceN41FreshS8L7Range171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range171Domain 171 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range171Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 173) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range171Keys erdos1011PriceN41FreshS8L7Range171Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range171

end ProofLab.Erdos1011N41
