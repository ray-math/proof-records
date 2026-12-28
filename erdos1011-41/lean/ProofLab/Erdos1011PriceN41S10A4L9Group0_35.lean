import ProofLab.Erdos1011PriceN41S10A4L9Range765
import ProofLab.Erdos1011PriceN41S10A4L9Range766
import ProofLab.Erdos1011PriceN41S10A4L9Range767
import ProofLab.Erdos1011PriceN41S10A4L9Range768
import ProofLab.Erdos1011PriceN41S10A4L9Range777
import ProofLab.Erdos1011PriceN41S10A4L9Range782

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_35 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 787) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 766
  · exact erdos1011PriceN41S10A4L9Range765 (by omega) hJ hsub
  ·
    by_cases h : R < 767
    · exact erdos1011PriceN41S10A4L9Range766 (by omega) hJ hsub
    ·
      by_cases h : R < 768
      · exact erdos1011PriceN41S10A4L9Range767 (by omega) hJ hsub
      ·
        by_cases h : R < 777
        · exact erdos1011PriceN41S10A4L9Range768 (by omega) hJ hsub
        ·
          by_cases h : R < 782
          · exact erdos1011PriceN41S10A4L9Range777 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range782 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_35

end ProofLab.Erdos1011N41
