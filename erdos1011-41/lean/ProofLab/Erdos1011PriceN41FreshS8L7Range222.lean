import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range222Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 4, 2, 30⟩,
  ⟨222, 4, 4, 4, 30⟩,
  ⟨222, 8, 4, 4, 30⟩,
  ⟨222, 10, 4, 4, 48⟩,
  ⟨222, 16, 4, 2, 30⟩,
  ⟨222, 18, 4, 4, 46⟩,
  ⟨222, 20, 4, 4, 48⟩,
  ⟨222, 64, 4, 0, 28⟩,
  ⟨222, 66, 4, 2, 46⟩,
  ⟨222, 68, 4, 4, 46⟩,
  ⟨222, 72, 4, 4, 46⟩,
  ⟨222, 74, 3, 5, 58⟩,
  ⟨222, 80, 4, 2, 46⟩,
  ⟨222, 82, 4, 4, 56⟩,
  ⟨222, 84, 3, 5, 58⟩,
  ⟨222, 128, 4, 4, 30⟩,
  ⟨222, 130, 3, 5, 47⟩,
  ⟨222, 132, 2, 6, 44⟩,
  ⟨222, 136, 2, 6, 44⟩,
  ⟨222, 138, 2, 6, 52⟩,
  ⟨222, 144, 3, 5, 47⟩,
  ⟨222, 146, 2, 6, 52⟩,
  ⟨222, 148, 2, 6, 52⟩,
  ⟨222, 192, 4, 4, 46⟩,
  ⟨222, 194, 2, 6, 56⟩,
  ⟨222, 196, 2, 6, 52⟩,
  ⟨222, 200, 2, 6, 52⟩,
  ⟨222, 202, 2, 6, 58⟩,
  ⟨222, 208, 2, 6, 56⟩,
  ⟨222, 210, 2, 6, 58⟩,
  ⟨222, 212, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range222Keys : erdos1011PriceN41FreshS8L7Range222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range222Domain 222 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range222Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range222Keys erdos1011PriceN41FreshS8L7Range222Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range222

end ProofLab.Erdos1011N41
