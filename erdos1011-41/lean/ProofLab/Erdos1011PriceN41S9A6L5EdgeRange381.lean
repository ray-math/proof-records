import ProofLab.Erdos1011PriceS9A6L5EdgeRange381
import ProofLab.Erdos1011PriceN41S9A6L5EdgeBase
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S9A6L5EdgeRange381Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6)
      erdos1011PriceN41S9A6L5EdgeLimit erdos1011PriceN41S9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange381Table = true := by
  apply price_witness_recheck erdos1011PriceS9A6L5EdgeRange381Check
  decide +kernel

theorem erdos1011PriceN41S9A6L5EdgeRange381 {R J : Nat}
    (hR : 381 ≤ R ∧ R < 382) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange381Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange381Keys erdos1011PriceN41S9A6L5EdgeRange381Check hR hJdom hsub

#print axioms erdos1011PriceN41S9A6L5EdgeRange381


end ProofLab.Erdos1011N41
