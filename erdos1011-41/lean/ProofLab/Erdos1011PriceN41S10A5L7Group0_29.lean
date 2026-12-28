import ProofLab.Erdos1011PriceN41S10A5L7Range629
import ProofLab.Erdos1011PriceN41S10A5L7Range631
import ProofLab.Erdos1011PriceN41S10A5L7Range633
import ProofLab.Erdos1011PriceN41S10A5L7Range635
import ProofLab.Erdos1011PriceN41S10A5L7Range637
import ProofLab.Erdos1011PriceN41S10A5L7Range638

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_29 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 639) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 631
  · exact erdos1011PriceN41S10A5L7Range629 (by omega) hJ hsub
  ·
    by_cases h : R < 633
    · exact erdos1011PriceN41S10A5L7Range631 (by omega) hJ hsub
    ·
      by_cases h : R < 635
      · exact erdos1011PriceN41S10A5L7Range633 (by omega) hJ hsub
      ·
        by_cases h : R < 637
        · exact erdos1011PriceN41S10A5L7Range635 (by omega) hJ hsub
        ·
          by_cases h : R < 638
          · exact erdos1011PriceN41S10A5L7Range637 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range638 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_29

end ProofLab.Erdos1011N41
