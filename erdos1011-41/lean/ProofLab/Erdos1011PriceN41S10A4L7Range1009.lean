import ProofLab.Erdos1011PriceS10A4L7Range1009
import ProofLab.Erdos1011PriceN41S10A4L7Base
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A4L7Range1009Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4)
      erdos1011PriceN41S10A4L7Limit erdos1011PriceN41S10A4L7Bad erdos1011PriceS10A4L7Range1009Table = true := by
  apply price_witness_recheck erdos1011PriceS10A4L7Range1009Check
  decide +kernel

theorem erdos1011PriceN41S10A4L7Range1009 {R J : Nat}
    (hR : 1009 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1009Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1009Keys erdos1011PriceN41S10A4L7Range1009Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A4L7Range1009


end ProofLab.Erdos1011N41
