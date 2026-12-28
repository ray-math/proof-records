import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range218Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range218Table : List Erdos1011PriceWitness := [
  ⟨218, 2, 6, 2, 30⟩,
  ⟨218, 8, 6, 4, 32⟩,
  ⟨218, 10, 4, 4, 48⟩,
  ⟨218, 16, 6, 4, 32⟩,
  ⟨218, 18, 4, 4, 46⟩,
  ⟨218, 64, 6, 2, 30⟩,
  ⟨218, 66, 4, 4, 46⟩,
  ⟨218, 72, 4, 4, 46⟩,
  ⟨218, 74, 4, 4, 54⟩,
  ⟨218, 80, 4, 4, 48⟩,
  ⟨218, 82, 4, 4, 54⟩,
  ⟨218, 128, 4, 6, 28⟩,
  ⟨218, 130, 4, 6, 42⟩,
  ⟨218, 136, 3, 6, 41⟩,
  ⟨218, 138, 2, 6, 48⟩,
  ⟨218, 144, 3, 6, 41⟩,
  ⟨218, 146, 2, 6, 44⟩,
  ⟨218, 192, 4, 6, 42⟩,
  ⟨218, 194, 2, 6, 48⟩,
  ⟨218, 200, 2, 6, 44⟩,
  ⟨218, 202, 0, 8, 48⟩,
  ⟨218, 208, 2, 6, 48⟩,
  ⟨218, 210, 0, 8, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range218Keys : erdos1011PriceN41FreshS8L7Range218Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range218Domain 218 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range218Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range218Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range218 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 219) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range218Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range218Keys erdos1011PriceN41FreshS8L7Range218Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range218

end ProofLab.Erdos1011N41
