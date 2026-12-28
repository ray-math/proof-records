import ProofLab.Erdos1011PriceN41S10A6L5StarRange988
import ProofLab.Erdos1011PriceN41S10A6L5StarRange989
import ProofLab.Erdos1011PriceN41S10A6L5StarRange990
import ProofLab.Erdos1011PriceN41S10A6L5StarRange991
import ProofLab.Erdos1011PriceN41S10A6L5StarRange992
import ProofLab.Erdos1011PriceN41S10A6L5StarRange993

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_73 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 994) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 989
  · exact erdos1011PriceN41S10A6L5StarRange988 (by omega) hJ hsub
  ·
    by_cases h : R < 990
    · exact erdos1011PriceN41S10A6L5StarRange989 (by omega) hJ hsub
    ·
      by_cases h : R < 991
      · exact erdos1011PriceN41S10A6L5StarRange990 (by omega) hJ hsub
      ·
        by_cases h : R < 992
        · exact erdos1011PriceN41S10A6L5StarRange991 (by omega) hJ hsub
        ·
          by_cases h : R < 993
          · exact erdos1011PriceN41S10A6L5StarRange992 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange993 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_73

end ProofLab.Erdos1011N41
