import ProofLab.Erdos1011PriceN41S10A4L5Range789
import ProofLab.Erdos1011PriceN41S10A4L5Range792
import ProofLab.Erdos1011PriceN41S10A4L5Range795
import ProofLab.Erdos1011PriceN41S10A4L5Range797
import ProofLab.Erdos1011PriceN41S10A4L5Range799
import ProofLab.Erdos1011PriceN41S10A4L5Range803

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_49 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 806) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 792
  · exact erdos1011PriceN41S10A4L5Range789 (by omega) hJ hsub
  ·
    by_cases h : R < 795
    · exact erdos1011PriceN41S10A4L5Range792 (by omega) hJ hsub
    ·
      by_cases h : R < 797
      · exact erdos1011PriceN41S10A4L5Range795 (by omega) hJ hsub
      ·
        by_cases h : R < 799
        · exact erdos1011PriceN41S10A4L5Range797 (by omega) hJ hsub
        ·
          by_cases h : R < 803
          · exact erdos1011PriceN41S10A4L5Range799 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range803 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_49

end ProofLab.Erdos1011N41
