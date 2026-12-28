import ProofLab.Erdos1011PriceS10A4L5Range1022J2
import ProofLab.Erdos1011PriceN41S10A4L5Base
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A4L5Range1022J2Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4)
      erdos1011PriceN41S10A4L5Limit erdos1011PriceN41S10A4L5Bad erdos1011PriceS10A4L5Range1022J2Table = true := by
  apply price_witness_recheck erdos1011PriceS10A4L5Range1022J2Check
  decide +kernel

theorem erdos1011PriceN41S10A4L5Range1022J2 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 778 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1022J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1022J2Keys erdos1011PriceN41S10A4L5Range1022J2Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A4L5Range1022J2


end ProofLab.Erdos1011N41
