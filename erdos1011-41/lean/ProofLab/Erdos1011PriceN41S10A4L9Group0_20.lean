import ProofLab.Erdos1011PriceN41S10A4L9Range553
import ProofLab.Erdos1011PriceN41S10A4L9Range557
import ProofLab.Erdos1011PriceN41S10A4L9Range561
import ProofLab.Erdos1011PriceN41S10A4L9Range566
import ProofLab.Erdos1011PriceN41S10A4L9Range570
import ProofLab.Erdos1011PriceN41S10A4L9Range573

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_20 {R J : Nat}
    (hR : 553 ≤ R ∧ R < 575) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 557
  · exact erdos1011PriceN41S10A4L9Range553 (by omega) hJ hsub
  ·
    by_cases h : R < 561
    · exact erdos1011PriceN41S10A4L9Range557 (by omega) hJ hsub
    ·
      by_cases h : R < 566
      · exact erdos1011PriceN41S10A4L9Range561 (by omega) hJ hsub
      ·
        by_cases h : R < 570
        · exact erdos1011PriceN41S10A4L9Range566 (by omega) hJ hsub
        ·
          by_cases h : R < 573
          · exact erdos1011PriceN41S10A4L9Range570 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range573 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_20

end ProofLab.Erdos1011N41
