import ProofLab.Erdos1011PriceS10A5L9Range691
import ProofLab.Erdos1011PriceN41S10A5L9Base
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A5L9Range691Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5)
      erdos1011PriceN41S10A5L9Limit erdos1011PriceN41S10A5L9Bad erdos1011PriceS10A5L9Range691Table = true := by
  apply price_witness_recheck erdos1011PriceS10A5L9Range691Check
  decide +kernel

theorem erdos1011PriceN41S10A5L9Range691 {R J : Nat}
    (hR : 691 ≤ R ∧ R < 693) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range691Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range691Keys erdos1011PriceN41S10A5L9Range691Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A5L9Range691


end ProofLab.Erdos1011N41
