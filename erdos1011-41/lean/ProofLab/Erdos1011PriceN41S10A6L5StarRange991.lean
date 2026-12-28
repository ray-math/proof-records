import ProofLab.Erdos1011PriceN41S10A6L5StarRange991J0
import ProofLab.Erdos1011PriceN41S10A6L5StarRange991J1
import ProofLab.Erdos1011PriceN41S10A6L5StarRange991J2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarRange991 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 453
  · exact erdos1011PriceN41S10A6L5StarRange991J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 906
    · exact erdos1011PriceN41S10A6L5StarRange991J1 hR hJ (by omega) hsub
    ·
      exact erdos1011PriceN41S10A6L5StarRange991J2 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A6L5StarRange991

end ProofLab.Erdos1011N41
