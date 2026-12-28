import ProofLab.Erdos1011PriceN41S10A4L9Range821
import ProofLab.Erdos1011PriceN41S10A4L9Range823
import ProofLab.Erdos1011PriceN41S10A4L9Range825
import ProofLab.Erdos1011PriceN41S10A4L9Range827
import ProofLab.Erdos1011PriceN41S10A4L9Range829
import ProofLab.Erdos1011PriceN41S10A4L9Range830

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_38 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 831) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 823
  · exact erdos1011PriceN41S10A4L9Range821 (by omega) hJ hsub
  ·
    by_cases h : R < 825
    · exact erdos1011PriceN41S10A4L9Range823 (by omega) hJ hsub
    ·
      by_cases h : R < 827
      · exact erdos1011PriceN41S10A4L9Range825 (by omega) hJ hsub
      ·
        by_cases h : R < 829
        · exact erdos1011PriceN41S10A4L9Range827 (by omega) hJ hsub
        ·
          by_cases h : R < 830
          · exact erdos1011PriceN41S10A4L9Range829 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range830 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_38

end ProofLab.Erdos1011N41
