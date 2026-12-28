import ProofLab.Erdos1011PriceN41S10A6L5StarRange919
import ProofLab.Erdos1011PriceN41S10A6L5StarRange920
import ProofLab.Erdos1011PriceN41S10A6L5StarRange922
import ProofLab.Erdos1011PriceN41S10A6L5StarRange923
import ProofLab.Erdos1011PriceN41S10A6L5StarRange924
import ProofLab.Erdos1011PriceN41S10A6L5StarRange925

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_63 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 920
  · exact erdos1011PriceN41S10A6L5StarRange919 (by omega) hJ hsub
  ·
    by_cases h : R < 922
    · exact erdos1011PriceN41S10A6L5StarRange920 (by omega) hJ hsub
    ·
      by_cases h : R < 923
      · exact erdos1011PriceN41S10A6L5StarRange922 (by omega) hJ hsub
      ·
        by_cases h : R < 924
        · exact erdos1011PriceN41S10A6L5StarRange923 (by omega) hJ hsub
        ·
          by_cases h : R < 925
          · exact erdos1011PriceN41S10A6L5StarRange924 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange925 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_63

end ProofLab.Erdos1011N41
