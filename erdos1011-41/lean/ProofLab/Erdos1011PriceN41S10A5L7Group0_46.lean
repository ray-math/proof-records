import ProofLab.Erdos1011PriceN41S10A5L7Range827
import ProofLab.Erdos1011PriceN41S10A5L7Range828
import ProofLab.Erdos1011PriceN41S10A5L7Range829
import ProofLab.Erdos1011PriceN41S10A5L7Range830
import ProofLab.Erdos1011PriceN41S10A5L7Range831
import ProofLab.Erdos1011PriceN41S10A5L7Range832

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_46 {R J : Nat}
    (hR : 827 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 828
  · exact erdos1011PriceN41S10A5L7Range827 (by omega) hJ hsub
  ·
    by_cases h : R < 829
    · exact erdos1011PriceN41S10A5L7Range828 (by omega) hJ hsub
    ·
      by_cases h : R < 830
      · exact erdos1011PriceN41S10A5L7Range829 (by omega) hJ hsub
      ·
        by_cases h : R < 831
        · exact erdos1011PriceN41S10A5L7Range830 (by omega) hJ hsub
        ·
          by_cases h : R < 832
          · exact erdos1011PriceN41S10A5L7Range831 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range832 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_46

end ProofLab.Erdos1011N41
