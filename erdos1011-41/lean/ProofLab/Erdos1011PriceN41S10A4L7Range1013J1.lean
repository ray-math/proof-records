import ProofLab.Erdos1011PriceS10A4L7Range1013J1
import ProofLab.Erdos1011PriceN41S10A4L7Base
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A4L7Range1013J1Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4)
      erdos1011PriceN41S10A4L7Limit erdos1011PriceN41S10A4L7Bad erdos1011PriceS10A4L7Range1013J1Table = true := by
  apply price_witness_recheck erdos1011PriceS10A4L7Range1013J1Check
  decide +kernel

theorem erdos1011PriceN41S10A4L7Range1013J1 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1013J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1013J1Keys erdos1011PriceN41S10A4L7Range1013J1Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A4L7Range1013J1


end ProofLab.Erdos1011N41
