import ProofLab.Erdos1011PriceN41S10A6L5StarRange896
import ProofLab.Erdos1011PriceN41S10A6L5StarRange901
import ProofLab.Erdos1011PriceN41S10A6L5StarRange903
import ProofLab.Erdos1011PriceN41S10A6L5StarRange905
import ProofLab.Erdos1011PriceN41S10A6L5StarRange907
import ProofLab.Erdos1011PriceN41S10A6L5StarRange909

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_61 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 910) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 901
  · exact erdos1011PriceN41S10A6L5StarRange896 (by omega) hJ hsub
  ·
    by_cases h : R < 903
    · exact erdos1011PriceN41S10A6L5StarRange901 (by omega) hJ hsub
    ·
      by_cases h : R < 905
      · exact erdos1011PriceN41S10A6L5StarRange903 (by omega) hJ hsub
      ·
        by_cases h : R < 907
        · exact erdos1011PriceN41S10A6L5StarRange905 (by omega) hJ hsub
        ·
          by_cases h : R < 909
          · exact erdos1011PriceN41S10A6L5StarRange907 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange909 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_61

end ProofLab.Erdos1011N41
