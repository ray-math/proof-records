import ProofLab.Erdos1011PriceN41S10A4L9Range719
import ProofLab.Erdos1011PriceN41S10A4L9Range721
import ProofLab.Erdos1011PriceN41S10A4L9Range723
import ProofLab.Erdos1011PriceN41S10A4L9Range725
import ProofLab.Erdos1011PriceN41S10A4L9Range727
import ProofLab.Erdos1011PriceN41S10A4L9Range729

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_30 {R J : Nat}
    (hR : 719 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 721
  · exact erdos1011PriceN41S10A4L9Range719 (by omega) hJ hsub
  ·
    by_cases h : R < 723
    · exact erdos1011PriceN41S10A4L9Range721 (by omega) hJ hsub
    ·
      by_cases h : R < 725
      · exact erdos1011PriceN41S10A4L9Range723 (by omega) hJ hsub
      ·
        by_cases h : R < 727
        · exact erdos1011PriceN41S10A4L9Range725 (by omega) hJ hsub
        ·
          by_cases h : R < 729
          · exact erdos1011PriceN41S10A4L9Range727 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range729 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_30

end ProofLab.Erdos1011N41
