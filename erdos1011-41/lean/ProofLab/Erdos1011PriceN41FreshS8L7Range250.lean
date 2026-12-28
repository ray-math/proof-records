import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range250Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 4, 0, 28⟩,
  ⟨250, 8, 4, 2, 30⟩,
  ⟨250, 10, 4, 2, 46⟩,
  ⟨250, 16, 4, 4, 30⟩,
  ⟨250, 18, 4, 4, 46⟩,
  ⟨250, 32, 4, 4, 30⟩,
  ⟨250, 34, 4, 4, 46⟩,
  ⟨250, 40, 4, 4, 48⟩,
  ⟨250, 42, 3, 5, 58⟩,
  ⟨250, 64, 4, 2, 30⟩,
  ⟨250, 66, 4, 2, 46⟩,
  ⟨250, 72, 4, 4, 46⟩,
  ⟨250, 74, 4, 4, 56⟩,
  ⟨250, 80, 4, 4, 48⟩,
  ⟨250, 82, 3, 5, 58⟩,
  ⟨250, 128, 4, 4, 30⟩,
  ⟨250, 130, 4, 4, 46⟩,
  ⟨250, 136, 3, 5, 47⟩,
  ⟨250, 138, 2, 6, 56⟩,
  ⟨250, 144, 2, 6, 44⟩,
  ⟨250, 146, 2, 6, 52⟩,
  ⟨250, 160, 2, 6, 44⟩,
  ⟨250, 162, 2, 6, 52⟩,
  ⟨250, 168, 2, 6, 52⟩,
  ⟨250, 170, 2, 6, 58⟩,
  ⟨250, 192, 3, 5, 47⟩,
  ⟨250, 194, 2, 6, 56⟩,
  ⟨250, 200, 2, 6, 52⟩,
  ⟨250, 202, 2, 6, 58⟩,
  ⟨250, 208, 2, 6, 52⟩,
  ⟨250, 210, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range250Keys : erdos1011PriceN41FreshS8L7Range250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range250Domain 250 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range250Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range250Keys erdos1011PriceN41FreshS8L7Range250Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range250

end ProofLab.Erdos1011N41
