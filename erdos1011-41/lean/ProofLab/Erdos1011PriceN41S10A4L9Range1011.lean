import ProofLab.Erdos1011PriceS10A4L9Range1011
import ProofLab.Erdos1011PriceN41S10A4L9Base
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A4L9Range1011Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4)
      erdos1011PriceN41S10A4L9Limit erdos1011PriceN41S10A4L9Bad erdos1011PriceS10A4L9Range1011Table = true := by
  apply price_witness_recheck erdos1011PriceS10A4L9Range1011Check
  decide +kernel

theorem erdos1011PriceN41S10A4L9Range1011 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1011Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1011Keys erdos1011PriceN41S10A4L9Range1011Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A4L9Range1011


end ProofLab.Erdos1011N41
