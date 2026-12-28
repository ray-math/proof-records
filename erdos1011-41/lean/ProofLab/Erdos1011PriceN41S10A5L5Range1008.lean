import ProofLab.Erdos1011PriceS10A5L5Range1008
import ProofLab.Erdos1011PriceN41S10A5L5Base
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A5L5Range1008Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5)
      erdos1011PriceN41S10A5L5Limit erdos1011PriceN41S10A5L5Bad erdos1011PriceS10A5L5Range1008Table = true := by
  apply price_witness_recheck erdos1011PriceS10A5L5Range1008Check
  decide +kernel

theorem erdos1011PriceN41S10A5L5Range1008 {R J : Nat}
    (hR : 1008 ≤ R ∧ R < 1009) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1008Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1008Keys erdos1011PriceN41S10A5L5Range1008Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A5L5Range1008


end ProofLab.Erdos1011N41
