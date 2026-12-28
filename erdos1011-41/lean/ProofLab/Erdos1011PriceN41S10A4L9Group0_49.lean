import ProofLab.Erdos1011PriceN41S10A4L9Range937
import ProofLab.Erdos1011PriceN41S10A4L9Range938
import ProofLab.Erdos1011PriceN41S10A4L9Range939
import ProofLab.Erdos1011PriceN41S10A4L9Range940
import ProofLab.Erdos1011PriceN41S10A4L9Range941
import ProofLab.Erdos1011PriceN41S10A4L9Range942

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_49 {R J : Nat}
    (hR : 937 ≤ R ∧ R < 943) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 938
  · exact erdos1011PriceN41S10A4L9Range937 (by omega) hJ hsub
  ·
    by_cases h : R < 939
    · exact erdos1011PriceN41S10A4L9Range938 (by omega) hJ hsub
    ·
      by_cases h : R < 940
      · exact erdos1011PriceN41S10A4L9Range939 (by omega) hJ hsub
      ·
        by_cases h : R < 941
        · exact erdos1011PriceN41S10A4L9Range940 (by omega) hJ hsub
        ·
          by_cases h : R < 942
          · exact erdos1011PriceN41S10A4L9Range941 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range942 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_49

end ProofLab.Erdos1011N41
