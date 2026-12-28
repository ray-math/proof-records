import ProofLab.Erdos1011PriceN41S10A6L5StarRange1018
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1019
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1020
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1021
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1022
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1023

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_78 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 1019
  · exact erdos1011PriceN41S10A6L5StarRange1018 (by omega) hJ hsub
  ·
    by_cases h : R < 1020
    · exact erdos1011PriceN41S10A6L5StarRange1019 (by omega) hJ hsub
    ·
      by_cases h : R < 1021
      · exact erdos1011PriceN41S10A6L5StarRange1020 (by omega) hJ hsub
      ·
        by_cases h : R < 1022
        · exact erdos1011PriceN41S10A6L5StarRange1021 (by omega) hJ hsub
        ·
          by_cases h : R < 1023
          · exact erdos1011PriceN41S10A6L5StarRange1022 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange1023 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_78

end ProofLab.Erdos1011N41
