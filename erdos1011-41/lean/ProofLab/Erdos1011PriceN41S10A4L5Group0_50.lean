import ProofLab.Erdos1011PriceN41S10A4L5Range806
import ProofLab.Erdos1011PriceN41S10A4L5Range809
import ProofLab.Erdos1011PriceN41S10A4L5Range811
import ProofLab.Erdos1011PriceN41S10A4L5Range813
import ProofLab.Erdos1011PriceN41S10A4L5Range814
import ProofLab.Erdos1011PriceN41S10A4L5Range815

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_50 {R J : Nat}
    (hR : 806 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 809
  · exact erdos1011PriceN41S10A4L5Range806 (by omega) hJ hsub
  ·
    by_cases h : R < 811
    · exact erdos1011PriceN41S10A4L5Range809 (by omega) hJ hsub
    ·
      by_cases h : R < 813
      · exact erdos1011PriceN41S10A4L5Range811 (by omega) hJ hsub
      ·
        by_cases h : R < 814
        · exact erdos1011PriceN41S10A4L5Range813 (by omega) hJ hsub
        ·
          by_cases h : R < 815
          · exact erdos1011PriceN41S10A4L5Range814 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range815 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_50

end ProofLab.Erdos1011N41
