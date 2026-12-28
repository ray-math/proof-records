import ProofLab.Erdos1011PriceN41S10A4L9Range758
import ProofLab.Erdos1011PriceN41S10A4L9Range759
import ProofLab.Erdos1011PriceN41S10A4L9Range760
import ProofLab.Erdos1011PriceN41S10A4L9Range762
import ProofLab.Erdos1011PriceN41S10A4L9Range763
import ProofLab.Erdos1011PriceN41S10A4L9Range764

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_34 {R J : Nat}
    (hR : 758 ≤ R ∧ R < 765) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 759
  · exact erdos1011PriceN41S10A4L9Range758 (by omega) hJ hsub
  ·
    by_cases h : R < 760
    · exact erdos1011PriceN41S10A4L9Range759 (by omega) hJ hsub
    ·
      by_cases h : R < 762
      · exact erdos1011PriceN41S10A4L9Range760 (by omega) hJ hsub
      ·
        by_cases h : R < 763
        · exact erdos1011PriceN41S10A4L9Range762 (by omega) hJ hsub
        ·
          by_cases h : R < 764
          · exact erdos1011PriceN41S10A4L9Range763 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range764 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_34

end ProofLab.Erdos1011N41
