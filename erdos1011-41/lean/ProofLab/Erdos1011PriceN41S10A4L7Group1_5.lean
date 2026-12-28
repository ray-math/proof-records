import ProofLab.Erdos1011PriceN41S10A4L7Group0_30
import ProofLab.Erdos1011PriceN41S10A4L7Group0_31
import ProofLab.Erdos1011PriceN41S10A4L7Group0_32
import ProofLab.Erdos1011PriceN41S10A4L7Group0_33
import ProofLab.Erdos1011PriceN41S10A4L7Group0_34
import ProofLab.Erdos1011PriceN41S10A4L7Group0_35

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_5 {R J : Nat}
    (hR : 643 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 666
  · exact erdos1011PriceN41S10A4L7Group0_30 (by omega) hJ hsub
  ·
    by_cases h : R < 681
    · exact erdos1011PriceN41S10A4L7Group0_31 (by omega) hJ hsub
    ·
      by_cases h : R < 691
      · exact erdos1011PriceN41S10A4L7Group0_32 (by omega) hJ hsub
      ·
        by_cases h : R < 701
        · exact erdos1011PriceN41S10A4L7Group0_33 (by omega) hJ hsub
        ·
          by_cases h : R < 715
          · exact erdos1011PriceN41S10A4L7Group0_34 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_35 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_5

end ProofLab.Erdos1011N41
