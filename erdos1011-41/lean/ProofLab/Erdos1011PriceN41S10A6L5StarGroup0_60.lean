import ProofLab.Erdos1011PriceN41S10A6L5StarRange890
import ProofLab.Erdos1011PriceN41S10A6L5StarRange891
import ProofLab.Erdos1011PriceN41S10A6L5StarRange892
import ProofLab.Erdos1011PriceN41S10A6L5StarRange893
import ProofLab.Erdos1011PriceN41S10A6L5StarRange894
import ProofLab.Erdos1011PriceN41S10A6L5StarRange895

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_60 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 891
  · exact erdos1011PriceN41S10A6L5StarRange890 (by omega) hJ hsub
  ·
    by_cases h : R < 892
    · exact erdos1011PriceN41S10A6L5StarRange891 (by omega) hJ hsub
    ·
      by_cases h : R < 893
      · exact erdos1011PriceN41S10A6L5StarRange892 (by omega) hJ hsub
      ·
        by_cases h : R < 894
        · exact erdos1011PriceN41S10A6L5StarRange893 (by omega) hJ hsub
        ·
          by_cases h : R < 895
          · exact erdos1011PriceN41S10A6L5StarRange894 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange895 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_60

end ProofLab.Erdos1011N41
