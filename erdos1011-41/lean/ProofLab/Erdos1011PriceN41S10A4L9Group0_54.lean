import ProofLab.Erdos1011PriceN41S10A4L9Range978
import ProofLab.Erdos1011PriceN41S10A4L9Range979
import ProofLab.Erdos1011PriceN41S10A4L9Range980
import ProofLab.Erdos1011PriceN41S10A4L9Range981
import ProofLab.Erdos1011PriceN41S10A4L9Range982
import ProofLab.Erdos1011PriceN41S10A4L9Range983

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_54 {R J : Nat}
    (hR : 978 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 979
  · exact erdos1011PriceN41S10A4L9Range978 (by omega) hJ hsub
  ·
    by_cases h : R < 980
    · exact erdos1011PriceN41S10A4L9Range979 (by omega) hJ hsub
    ·
      by_cases h : R < 981
      · exact erdos1011PriceN41S10A4L9Range980 (by omega) hJ hsub
      ·
        by_cases h : R < 982
        · exact erdos1011PriceN41S10A4L9Range981 (by omega) hJ hsub
        ·
          by_cases h : R < 983
          · exact erdos1011PriceN41S10A4L9Range982 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range983 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_54

end ProofLab.Erdos1011N41
