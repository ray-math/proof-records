import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange629
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange631
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange633
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange635
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange637
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange638

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_29 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 639) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 631
  · exact erdos1011PriceN41S10A6L7EdgeRange629 (by omega) hJ hsub
  ·
    by_cases h : R < 633
    · exact erdos1011PriceN41S10A6L7EdgeRange631 (by omega) hJ hsub
    ·
      by_cases h : R < 635
      · exact erdos1011PriceN41S10A6L7EdgeRange633 (by omega) hJ hsub
      ·
        by_cases h : R < 637
        · exact erdos1011PriceN41S10A6L7EdgeRange635 (by omega) hJ hsub
        ·
          by_cases h : R < 638
          · exact erdos1011PriceN41S10A6L7EdgeRange637 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange638 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_29

end ProofLab.Erdos1011N41
