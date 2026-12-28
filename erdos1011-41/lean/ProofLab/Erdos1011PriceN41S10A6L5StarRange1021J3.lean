import ProofLab.Erdos1011PriceS10A6L5StarRange1021J3
import ProofLab.Erdos1011PriceN41S10A6L5StarBase
import ProofLab.Erdos1011N41PriceWitnessReuse

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41S10A6L5StarRange1021J3Check :
    erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6)
      erdos1011PriceN41S10A6L5StarLimit erdos1011PriceN41S10A6L5StarBad erdos1011PriceS10A6L5StarRange1021J3Table = true := by
  apply price_witness_recheck erdos1011PriceS10A6L5StarRange1021J3Check
  decide +kernel

theorem erdos1011PriceN41S10A6L5StarRange1021J3 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 961 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1021J3Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1021J3Keys erdos1011PriceN41S10A6L5StarRange1021J3Check hR hJdom hsub

#print axioms erdos1011PriceN41S10A6L5StarRange1021J3


end ProofLab.Erdos1011N41
