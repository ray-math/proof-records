import ProofLab.Erdos1011PriceN41S10A4L9Range807
import ProofLab.Erdos1011PriceN41S10A4L9Range810
import ProofLab.Erdos1011PriceN41S10A4L9Range812
import ProofLab.Erdos1011PriceN41S10A4L9Range814
import ProofLab.Erdos1011PriceN41S10A4L9Range815
import ProofLab.Erdos1011PriceN41S10A4L9Range818

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_37 {R J : Nat}
    (hR : 807 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 810
  · exact erdos1011PriceN41S10A4L9Range807 (by omega) hJ hsub
  ·
    by_cases h : R < 812
    · exact erdos1011PriceN41S10A4L9Range810 (by omega) hJ hsub
    ·
      by_cases h : R < 814
      · exact erdos1011PriceN41S10A4L9Range812 (by omega) hJ hsub
      ·
        by_cases h : R < 815
        · exact erdos1011PriceN41S10A4L9Range814 (by omega) hJ hsub
        ·
          by_cases h : R < 818
          · exact erdos1011PriceN41S10A4L9Range815 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range818 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_37

end ProofLab.Erdos1011N41
