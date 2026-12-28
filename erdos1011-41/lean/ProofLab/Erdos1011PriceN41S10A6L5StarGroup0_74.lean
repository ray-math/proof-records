import ProofLab.Erdos1011PriceN41S10A6L5StarRange994
import ProofLab.Erdos1011PriceN41S10A6L5StarRange995
import ProofLab.Erdos1011PriceN41S10A6L5StarRange996
import ProofLab.Erdos1011PriceN41S10A6L5StarRange997
import ProofLab.Erdos1011PriceN41S10A6L5StarRange998
import ProofLab.Erdos1011PriceN41S10A6L5StarRange999

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_74 {R J : Nat}
    (hR : 994 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 995
  · exact erdos1011PriceN41S10A6L5StarRange994 (by omega) hJ hsub
  ·
    by_cases h : R < 996
    · exact erdos1011PriceN41S10A6L5StarRange995 (by omega) hJ hsub
    ·
      by_cases h : R < 997
      · exact erdos1011PriceN41S10A6L5StarRange996 (by omega) hJ hsub
      ·
        by_cases h : R < 998
        · exact erdos1011PriceN41S10A6L5StarRange997 (by omega) hJ hsub
        ·
          by_cases h : R < 999
          · exact erdos1011PriceN41S10A6L5StarRange998 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange999 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_74

end ProofLab.Erdos1011N41
