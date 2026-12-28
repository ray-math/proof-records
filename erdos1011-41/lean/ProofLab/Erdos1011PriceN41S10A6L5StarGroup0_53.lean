import ProofLab.Erdos1011PriceN41S10A6L5StarRange832
import ProofLab.Erdos1011PriceN41S10A6L5StarRange837
import ProofLab.Erdos1011PriceN41S10A6L5StarRange839
import ProofLab.Erdos1011PriceN41S10A6L5StarRange841
import ProofLab.Erdos1011PriceN41S10A6L5StarRange843
import ProofLab.Erdos1011PriceN41S10A6L5StarRange845

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_53 {R J : Nat}
    (hR : 832 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 837
  · exact erdos1011PriceN41S10A6L5StarRange832 (by omega) hJ hsub
  ·
    by_cases h : R < 839
    · exact erdos1011PriceN41S10A6L5StarRange837 (by omega) hJ hsub
    ·
      by_cases h : R < 841
      · exact erdos1011PriceN41S10A6L5StarRange839 (by omega) hJ hsub
      ·
        by_cases h : R < 843
        · exact erdos1011PriceN41S10A6L5StarRange841 (by omega) hJ hsub
        ·
          by_cases h : R < 845
          · exact erdos1011PriceN41S10A6L5StarRange843 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange845 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_53

end ProofLab.Erdos1011N41
