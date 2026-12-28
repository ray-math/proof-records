import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range175Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range175Table : List Erdos1011PriceWitness := [
  ⟨175, 1, 4, 2, 30⟩,
  ⟨175, 2, 4, 4, 30⟩,
  ⟨175, 4, 4, 4, 30⟩,
  ⟨175, 5, 4, 4, 48⟩,
  ⟨175, 8, 4, 2, 30⟩,
  ⟨175, 9, 4, 4, 46⟩,
  ⟨175, 10, 4, 4, 48⟩,
  ⟨175, 32, 4, 0, 28⟩,
  ⟨175, 33, 4, 2, 46⟩,
  ⟨175, 34, 4, 4, 46⟩,
  ⟨175, 36, 4, 4, 46⟩,
  ⟨175, 37, 3, 5, 58⟩,
  ⟨175, 40, 4, 2, 46⟩,
  ⟨175, 41, 4, 4, 56⟩,
  ⟨175, 42, 3, 5, 58⟩,
  ⟨175, 128, 4, 4, 30⟩,
  ⟨175, 129, 3, 5, 47⟩,
  ⟨175, 130, 2, 6, 44⟩,
  ⟨175, 132, 2, 6, 44⟩,
  ⟨175, 133, 2, 6, 52⟩,
  ⟨175, 136, 3, 5, 47⟩,
  ⟨175, 137, 2, 6, 52⟩,
  ⟨175, 138, 2, 6, 52⟩,
  ⟨175, 160, 4, 4, 46⟩,
  ⟨175, 161, 2, 6, 56⟩,
  ⟨175, 162, 2, 6, 52⟩,
  ⟨175, 164, 2, 6, 52⟩,
  ⟨175, 165, 2, 6, 58⟩,
  ⟨175, 168, 2, 6, 56⟩,
  ⟨175, 169, 2, 6, 58⟩,
  ⟨175, 170, 2, 6, 58⟩,
  ⟨176, 16, 6, 6, 20⟩,
  ⟨176, 32, 6, 6, 20⟩,
  ⟨176, 128, 6, 6, 20⟩,
  ⟨176, 144, 6, 8, 28⟩,
  ⟨176, 160, 6, 8, 28⟩]

theorem erdos1011PriceN41FreshS8L7Range175Keys : erdos1011PriceN41FreshS8L7Range175Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range175Domain 175 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range175Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range175Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range175 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 177) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range175Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range175Keys erdos1011PriceN41FreshS8L7Range175Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range175

end ProofLab.Erdos1011N41
