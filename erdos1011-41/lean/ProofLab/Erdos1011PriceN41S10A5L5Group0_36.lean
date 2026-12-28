import ProofLab.Erdos1011PriceN41S10A5L5Range653
import ProofLab.Erdos1011PriceN41S10A5L5Range657
import ProofLab.Erdos1011PriceN41S10A5L5Range661
import ProofLab.Erdos1011PriceN41S10A5L5Range664
import ProofLab.Erdos1011PriceN41S10A5L5Range667
import ProofLab.Erdos1011PriceN41S10A5L5Range669

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_36 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 657
  · exact erdos1011PriceN41S10A5L5Range653 (by omega) hJ hsub
  ·
    by_cases h : R < 661
    · exact erdos1011PriceN41S10A5L5Range657 (by omega) hJ hsub
    ·
      by_cases h : R < 664
      · exact erdos1011PriceN41S10A5L5Range661 (by omega) hJ hsub
      ·
        by_cases h : R < 667
        · exact erdos1011PriceN41S10A5L5Range664 (by omega) hJ hsub
        ·
          by_cases h : R < 669
          · exact erdos1011PriceN41S10A5L5Range667 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range669 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_36

end ProofLab.Erdos1011N41
