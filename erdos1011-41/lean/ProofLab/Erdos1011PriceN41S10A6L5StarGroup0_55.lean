import ProofLab.Erdos1011PriceN41S10A6L5StarRange855
import ProofLab.Erdos1011PriceN41S10A6L5StarRange856
import ProofLab.Erdos1011PriceN41S10A6L5StarRange858
import ProofLab.Erdos1011PriceN41S10A6L5StarRange859
import ProofLab.Erdos1011PriceN41S10A6L5StarRange860
import ProofLab.Erdos1011PriceN41S10A6L5StarRange861

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_55 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 856
  · exact erdos1011PriceN41S10A6L5StarRange855 (by omega) hJ hsub
  ·
    by_cases h : R < 858
    · exact erdos1011PriceN41S10A6L5StarRange856 (by omega) hJ hsub
    ·
      by_cases h : R < 859
      · exact erdos1011PriceN41S10A6L5StarRange858 (by omega) hJ hsub
      ·
        by_cases h : R < 860
        · exact erdos1011PriceN41S10A6L5StarRange859 (by omega) hJ hsub
        ·
          by_cases h : R < 861
          · exact erdos1011PriceN41S10A6L5StarRange860 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange861 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_55

end ProofLab.Erdos1011N41
