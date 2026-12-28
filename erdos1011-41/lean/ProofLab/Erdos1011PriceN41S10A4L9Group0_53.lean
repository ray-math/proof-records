import ProofLab.Erdos1011PriceN41S10A4L9Range969
import ProofLab.Erdos1011PriceN41S10A4L9Range971
import ProofLab.Erdos1011PriceN41S10A4L9Range973
import ProofLab.Erdos1011PriceN41S10A4L9Range974
import ProofLab.Erdos1011PriceN41S10A4L9Range975
import ProofLab.Erdos1011PriceN41S10A4L9Range976

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_53 {R J : Nat}
    (hR : 969 ≤ R ∧ R < 978) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 971
  · exact erdos1011PriceN41S10A4L9Range969 (by omega) hJ hsub
  ·
    by_cases h : R < 973
    · exact erdos1011PriceN41S10A4L9Range971 (by omega) hJ hsub
    ·
      by_cases h : R < 974
      · exact erdos1011PriceN41S10A4L9Range973 (by omega) hJ hsub
      ·
        by_cases h : R < 975
        · exact erdos1011PriceN41S10A4L9Range974 (by omega) hJ hsub
        ·
          by_cases h : R < 976
          · exact erdos1011PriceN41S10A4L9Range975 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range976 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_53

end ProofLab.Erdos1011N41
