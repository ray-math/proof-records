import ProofLab.Erdos1011PriceS10A6L5StarRange1012J1
import ProofLab.Erdos1011PriceN41S10A6L5StarBase
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A6L5StarRange1012J1Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6)
      erdos1011PriceN41S10A6L5StarLimit erdos1011PriceN41S10A6L5StarBad erdos1011PriceS10A6L5StarRange1012J1Table = true := by
  apply price_witness_recheck erdos1011PriceS10A6L5StarRange1012J1Check
  decide +kernel

theorem erdos1011PriceN41S10A6L5StarRange1012J1 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 644 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1012J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1012J1Keys erdos1011PriceN41S10A6L5StarRange1012J1Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A6L5StarRange1012J1


end ProofLab.Erdos1011N41
