import ProofLab.Erdos1011PriceN41S10A4L5Range500
import ProofLab.Erdos1011PriceN41S10A4L5Range501
import ProofLab.Erdos1011PriceN41S10A4L5Range502
import ProofLab.Erdos1011PriceN41S10A4L5Range503
import ProofLab.Erdos1011PriceN41S10A4L5Range504
import ProofLab.Erdos1011PriceN41S10A4L5Range505

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_27 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 506) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 501
  · exact erdos1011PriceN41S10A4L5Range500 (by omega) hJ hsub
  ·
    by_cases h : R < 502
    · exact erdos1011PriceN41S10A4L5Range501 (by omega) hJ hsub
    ·
      by_cases h : R < 503
      · exact erdos1011PriceN41S10A4L5Range502 (by omega) hJ hsub
      ·
        by_cases h : R < 504
        · exact erdos1011PriceN41S10A4L5Range503 (by omega) hJ hsub
        ·
          by_cases h : R < 505
          · exact erdos1011PriceN41S10A4L5Range504 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range505 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_27

end ProofLab.Erdos1011N41
