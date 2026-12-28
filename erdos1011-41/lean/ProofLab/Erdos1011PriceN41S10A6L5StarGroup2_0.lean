import ProofLab.Erdos1011PriceN41S10A6L5StarGroup1_0
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup1_1
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup1_2
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup1_3
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup1_4
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup1_5

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup2_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 220
  · exact erdos1011PriceN41S10A6L5StarGroup1_0 (by omega) hJ hsub
  ·
    by_cases h : R < 333
    · exact erdos1011PriceN41S10A6L5StarGroup1_1 (by omega) hJ hsub
    ·
      by_cases h : R < 422
      · exact erdos1011PriceN41S10A6L5StarGroup1_2 (by omega) hJ hsub
      ·
        by_cases h : R < 478
        · exact erdos1011PriceN41S10A6L5StarGroup1_3 (by omega) hJ hsub
        ·
          by_cases h : R < 558
          · exact erdos1011PriceN41S10A6L5StarGroup1_4 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarGroup1_5 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup2_0

end ProofLab.Erdos1011N41
