import ProofLab.Erdos1011PriceN41S10A5L5Range741
import ProofLab.Erdos1011PriceN41S10A5L5Range742
import ProofLab.Erdos1011PriceN41S10A5L5Range743
import ProofLab.Erdos1011PriceN41S10A5L5Range744
import ProofLab.Erdos1011PriceN41S10A5L5Range745
import ProofLab.Erdos1011PriceN41S10A5L5Range746

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_44 {R J : Nat}
    (hR : 741 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 742
  · exact erdos1011PriceN41S10A5L5Range741 (by omega) hJ hsub
  ·
    by_cases h : R < 743
    · exact erdos1011PriceN41S10A5L5Range742 (by omega) hJ hsub
    ·
      by_cases h : R < 744
      · exact erdos1011PriceN41S10A5L5Range743 (by omega) hJ hsub
      ·
        by_cases h : R < 745
        · exact erdos1011PriceN41S10A5L5Range744 (by omega) hJ hsub
        ·
          by_cases h : R < 746
          · exact erdos1011PriceN41S10A5L5Range745 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range746 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_44

end ProofLab.Erdos1011N41
