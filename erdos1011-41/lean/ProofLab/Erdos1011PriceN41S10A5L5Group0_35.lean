import ProofLab.Erdos1011PriceN41S10A5L5Range636
import ProofLab.Erdos1011PriceN41S10A5L5Range637
import ProofLab.Erdos1011PriceN41S10A5L5Range638
import ProofLab.Erdos1011PriceN41S10A5L5Range639
import ProofLab.Erdos1011PriceN41S10A5L5Range640
import ProofLab.Erdos1011PriceN41S10A5L5Range648

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_35 {R J : Nat}
    (hR : 636 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 637
  · exact erdos1011PriceN41S10A5L5Range636 (by omega) hJ hsub
  ·
    by_cases h : R < 638
    · exact erdos1011PriceN41S10A5L5Range637 (by omega) hJ hsub
    ·
      by_cases h : R < 639
      · exact erdos1011PriceN41S10A5L5Range638 (by omega) hJ hsub
      ·
        by_cases h : R < 640
        · exact erdos1011PriceN41S10A5L5Range639 (by omega) hJ hsub
        ·
          by_cases h : R < 648
          · exact erdos1011PriceN41S10A5L5Range640 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range648 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_35

end ProofLab.Erdos1011N41
