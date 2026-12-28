import ProofLab.Erdos1011PriceN41S10A5L7Range739
import ProofLab.Erdos1011PriceN41S10A5L7Range741
import ProofLab.Erdos1011PriceN41S10A5L7Range743
import ProofLab.Erdos1011PriceN41S10A5L7Range745
import ProofLab.Erdos1011PriceN41S10A5L7Range746
import ProofLab.Erdos1011PriceN41S10A5L7Range747

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_38 {R J : Nat}
    (hR : 739 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 741
  · exact erdos1011PriceN41S10A5L7Range739 (by omega) hJ hsub
  ·
    by_cases h : R < 743
    · exact erdos1011PriceN41S10A5L7Range741 (by omega) hJ hsub
    ·
      by_cases h : R < 745
      · exact erdos1011PriceN41S10A5L7Range743 (by omega) hJ hsub
      ·
        by_cases h : R < 746
        · exact erdos1011PriceN41S10A5L7Range745 (by omega) hJ hsub
        ·
          by_cases h : R < 747
          · exact erdos1011PriceN41S10A5L7Range746 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range747 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_38

end ProofLab.Erdos1011N41
