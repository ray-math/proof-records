import ProofLab.Erdos1011PriceN41S10A6L5StarRange1019J0
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1019J1
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1019J2
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1019J3

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarRange1019 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 321
  · exact erdos1011PriceN41S10A6L5StarRange1019J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 641
    · exact erdos1011PriceN41S10A6L5StarRange1019J1 hR hJ (by omega) hsub
    ·
      by_cases hj : J < 961
      · exact erdos1011PriceN41S10A6L5StarRange1019J2 hR hJ (by omega) hsub
      ·
        exact erdos1011PriceN41S10A6L5StarRange1019J3 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A6L5StarRange1019

end ProofLab.Erdos1011N41
