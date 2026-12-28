import ProofLab.Erdos1011PriceN41S10A4L5Range817
import ProofLab.Erdos1011PriceN41S10A4L5Range819
import ProofLab.Erdos1011PriceN41S10A4L5Range821
import ProofLab.Erdos1011PriceN41S10A4L5Range822
import ProofLab.Erdos1011PriceN41S10A4L5Range823
import ProofLab.Erdos1011PriceN41S10A4L5Range824

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_51 {R J : Nat}
    (hR : 817 ≤ R ∧ R < 826) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 819
  · exact erdos1011PriceN41S10A4L5Range817 (by omega) hJ hsub
  ·
    by_cases h : R < 821
    · exact erdos1011PriceN41S10A4L5Range819 (by omega) hJ hsub
    ·
      by_cases h : R < 822
      · exact erdos1011PriceN41S10A4L5Range821 (by omega) hJ hsub
      ·
        by_cases h : R < 823
        · exact erdos1011PriceN41S10A4L5Range822 (by omega) hJ hsub
        ·
          by_cases h : R < 824
          · exact erdos1011PriceN41S10A4L5Range823 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range824 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_51

end ProofLab.Erdos1011N41
