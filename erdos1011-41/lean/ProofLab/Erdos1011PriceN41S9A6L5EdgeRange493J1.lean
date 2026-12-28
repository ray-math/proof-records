import ProofLab.Erdos1011PriceS9A6L5EdgeRange493J1
import ProofLab.Erdos1011PriceN41S9A6L5EdgeBase
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S9A6L5EdgeRange493J1Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6)
      erdos1011PriceN41S9A6L5EdgeLimit erdos1011PriceN41S9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange493J1Table = true := by
  apply price_witness_recheck erdos1011PriceS9A6L5EdgeRange493J1Check
  decide +kernel

theorem erdos1011PriceN41S9A6L5EdgeRange493J1 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 421 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange493J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange493J1Keys erdos1011PriceN41S9A6L5EdgeRange493J1Check hR hJdom hsub

#print axioms erdos1011PriceN41S9A6L5EdgeRange493J1


end ProofLab.Erdos1011N41
