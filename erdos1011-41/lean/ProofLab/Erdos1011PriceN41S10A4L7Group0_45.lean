import ProofLab.Erdos1011PriceN41S10A4L7Range821
import ProofLab.Erdos1011PriceN41S10A4L7Range823
import ProofLab.Erdos1011PriceN41S10A4L7Range825
import ProofLab.Erdos1011PriceN41S10A4L7Range827
import ProofLab.Erdos1011PriceN41S10A4L7Range828
import ProofLab.Erdos1011PriceN41S10A4L7Range829

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_45 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 830) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 823
  · exact erdos1011PriceN41S10A4L7Range821 (by omega) hJ hsub
  ·
    by_cases h : R < 825
    · exact erdos1011PriceN41S10A4L7Range823 (by omega) hJ hsub
    ·
      by_cases h : R < 827
      · exact erdos1011PriceN41S10A4L7Range825 (by omega) hJ hsub
      ·
        by_cases h : R < 828
        · exact erdos1011PriceN41S10A4L7Range827 (by omega) hJ hsub
        ·
          by_cases h : R < 829
          · exact erdos1011PriceN41S10A4L7Range828 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range829 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_45

end ProofLab.Erdos1011N41
