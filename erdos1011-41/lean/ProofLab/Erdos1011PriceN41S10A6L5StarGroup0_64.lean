import ProofLab.Erdos1011PriceN41S10A6L5StarRange926
import ProofLab.Erdos1011PriceN41S10A6L5StarRange927
import ProofLab.Erdos1011PriceN41S10A6L5StarRange928
import ProofLab.Erdos1011PriceN41S10A6L5StarRange931
import ProofLab.Erdos1011PriceN41S10A6L5StarRange933
import ProofLab.Erdos1011PriceN41S10A6L5StarRange934

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_64 {R J : Nat}
    (hR : 926 ≤ R ∧ R < 935) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 927
  · exact erdos1011PriceN41S10A6L5StarRange926 (by omega) hJ hsub
  ·
    by_cases h : R < 928
    · exact erdos1011PriceN41S10A6L5StarRange927 (by omega) hJ hsub
    ·
      by_cases h : R < 931
      · exact erdos1011PriceN41S10A6L5StarRange928 (by omega) hJ hsub
      ·
        by_cases h : R < 933
        · exact erdos1011PriceN41S10A6L5StarRange931 (by omega) hJ hsub
        ·
          by_cases h : R < 934
          · exact erdos1011PriceN41S10A6L5StarRange933 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange934 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_64

end ProofLab.Erdos1011N41
