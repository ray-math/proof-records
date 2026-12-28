import ProofLab.Erdos1011PriceN41S10A4L9Range787
import ProofLab.Erdos1011PriceN41S10A4L9Range791
import ProofLab.Erdos1011PriceN41S10A4L9Range794
import ProofLab.Erdos1011PriceN41S10A4L9Range797
import ProofLab.Erdos1011PriceN41S10A4L9Range799
import ProofLab.Erdos1011PriceN41S10A4L9Range803

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_36 {R J : Nat}
    (hR : 787 ≤ R ∧ R < 807) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 791
  · exact erdos1011PriceN41S10A4L9Range787 (by omega) hJ hsub
  ·
    by_cases h : R < 794
    · exact erdos1011PriceN41S10A4L9Range791 (by omega) hJ hsub
    ·
      by_cases h : R < 797
      · exact erdos1011PriceN41S10A4L9Range794 (by omega) hJ hsub
      ·
        by_cases h : R < 799
        · exact erdos1011PriceN41S10A4L9Range797 (by omega) hJ hsub
        ·
          by_cases h : R < 803
          · exact erdos1011PriceN41S10A4L9Range799 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range803 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_36

end ProofLab.Erdos1011N41
