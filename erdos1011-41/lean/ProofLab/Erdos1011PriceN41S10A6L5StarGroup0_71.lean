import ProofLab.Erdos1011PriceN41S10A6L5StarRange975
import ProofLab.Erdos1011PriceN41S10A6L5StarRange976
import ProofLab.Erdos1011PriceN41S10A6L5StarRange978
import ProofLab.Erdos1011PriceN41S10A6L5StarRange979
import ProofLab.Erdos1011PriceN41S10A6L5StarRange980
import ProofLab.Erdos1011PriceN41S10A6L5StarRange981

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_71 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 976
  · exact erdos1011PriceN41S10A6L5StarRange975 (by omega) hJ hsub
  ·
    by_cases h : R < 978
    · exact erdos1011PriceN41S10A6L5StarRange976 (by omega) hJ hsub
    ·
      by_cases h : R < 979
      · exact erdos1011PriceN41S10A6L5StarRange978 (by omega) hJ hsub
      ·
        by_cases h : R < 980
        · exact erdos1011PriceN41S10A6L5StarRange979 (by omega) hJ hsub
        ·
          by_cases h : R < 981
          · exact erdos1011PriceN41S10A6L5StarRange980 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange981 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_71

end ProofLab.Erdos1011N41
