import ProofLab.Erdos1011PriceN41S10A4L5Range747
import ProofLab.Erdos1011PriceN41S10A4L5Range748
import ProofLab.Erdos1011PriceN41S10A4L5Range749
import ProofLab.Erdos1011PriceN41S10A4L5Range750
import ProofLab.Erdos1011PriceN41S10A4L5Range751
import ProofLab.Erdos1011PriceN41S10A4L5Range752

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_45 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 754) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 748
  · exact erdos1011PriceN41S10A4L5Range747 (by omega) hJ hsub
  ·
    by_cases h : R < 749
    · exact erdos1011PriceN41S10A4L5Range748 (by omega) hJ hsub
    ·
      by_cases h : R < 750
      · exact erdos1011PriceN41S10A4L5Range749 (by omega) hJ hsub
      ·
        by_cases h : R < 751
        · exact erdos1011PriceN41S10A4L5Range750 (by omega) hJ hsub
        ·
          by_cases h : R < 752
          · exact erdos1011PriceN41S10A4L5Range751 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range752 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_45

end ProofLab.Erdos1011N41
