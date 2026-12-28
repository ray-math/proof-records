import ProofLab.Erdos1011PriceN41S10A6L5StarRange941
import ProofLab.Erdos1011PriceN41S10A6L5StarRange942
import ProofLab.Erdos1011PriceN41S10A6L5StarRange943
import ProofLab.Erdos1011PriceN41S10A6L5StarRange944
import ProofLab.Erdos1011PriceN41S10A6L5StarRange946
import ProofLab.Erdos1011PriceN41S10A6L5StarRange947

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_66 {R J : Nat}
    (hR : 941 ≤ R ∧ R < 948) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 942
  · exact erdos1011PriceN41S10A6L5StarRange941 (by omega) hJ hsub
  ·
    by_cases h : R < 943
    · exact erdos1011PriceN41S10A6L5StarRange942 (by omega) hJ hsub
    ·
      by_cases h : R < 944
      · exact erdos1011PriceN41S10A6L5StarRange943 (by omega) hJ hsub
      ·
        by_cases h : R < 946
        · exact erdos1011PriceN41S10A6L5StarRange944 (by omega) hJ hsub
        ·
          by_cases h : R < 947
          · exact erdos1011PriceN41S10A6L5StarRange946 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange947 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_66

end ProofLab.Erdos1011N41
