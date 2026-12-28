import ProofLab.Erdos1011PriceN41S10A4L9Range895
import ProofLab.Erdos1011PriceN41S10A4L9Range896
import ProofLab.Erdos1011PriceN41S10A4L9Range902
import ProofLab.Erdos1011PriceN41S10A4L9Range906
import ProofLab.Erdos1011PriceN41S10A4L9Range909
import ProofLab.Erdos1011PriceN41S10A4L9Range911

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_46 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 914) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 896
  · exact erdos1011PriceN41S10A4L9Range895 (by omega) hJ hsub
  ·
    by_cases h : R < 902
    · exact erdos1011PriceN41S10A4L9Range896 (by omega) hJ hsub
    ·
      by_cases h : R < 906
      · exact erdos1011PriceN41S10A4L9Range902 (by omega) hJ hsub
      ·
        by_cases h : R < 909
        · exact erdos1011PriceN41S10A4L9Range906 (by omega) hJ hsub
        ·
          by_cases h : R < 911
          · exact erdos1011PriceN41S10A4L9Range909 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range911 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_46

end ProofLab.Erdos1011N41
