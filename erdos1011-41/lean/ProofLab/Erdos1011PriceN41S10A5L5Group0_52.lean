import ProofLab.Erdos1011PriceN41S10A5L5Range826
import ProofLab.Erdos1011PriceN41S10A5L5Range827
import ProofLab.Erdos1011PriceN41S10A5L5Range828
import ProofLab.Erdos1011PriceN41S10A5L5Range829
import ProofLab.Erdos1011PriceN41S10A5L5Range830
import ProofLab.Erdos1011PriceN41S10A5L5Range831

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_52 {R J : Nat}
    (hR : 826 ≤ R ∧ R < 832) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 827
  · exact erdos1011PriceN41S10A5L5Range826 (by omega) hJ hsub
  ·
    by_cases h : R < 828
    · exact erdos1011PriceN41S10A5L5Range827 (by omega) hJ hsub
    ·
      by_cases h : R < 829
      · exact erdos1011PriceN41S10A5L5Range828 (by omega) hJ hsub
      ·
        by_cases h : R < 830
        · exact erdos1011PriceN41S10A5L5Range829 (by omega) hJ hsub
        ·
          by_cases h : R < 831
          · exact erdos1011PriceN41S10A5L5Range830 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range831 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_52

end ProofLab.Erdos1011N41
