import ProofLab.Erdos1011PriceN41S10A5L5Range926
import ProofLab.Erdos1011PriceN41S10A5L5Range927
import ProofLab.Erdos1011PriceN41S10A5L5Range928
import ProofLab.Erdos1011PriceN41S10A5L5Range931
import ProofLab.Erdos1011PriceN41S10A5L5Range933
import ProofLab.Erdos1011PriceN41S10A5L5Range934

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_64 {R J : Nat}
    (hR : 926 ≤ R ∧ R < 935) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 927
  · exact erdos1011PriceN41S10A5L5Range926 (by omega) hJ hsub
  ·
    by_cases h : R < 928
    · exact erdos1011PriceN41S10A5L5Range927 (by omega) hJ hsub
    ·
      by_cases h : R < 931
      · exact erdos1011PriceN41S10A5L5Range928 (by omega) hJ hsub
      ·
        by_cases h : R < 933
        · exact erdos1011PriceN41S10A5L5Range931 (by omega) hJ hsub
        ·
          by_cases h : R < 934
          · exact erdos1011PriceN41S10A5L5Range933 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range934 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_64

end ProofLab.Erdos1011N41
