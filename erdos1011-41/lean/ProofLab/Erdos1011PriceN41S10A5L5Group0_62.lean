import ProofLab.Erdos1011PriceN41S10A5L5Range910
import ProofLab.Erdos1011PriceN41S10A5L5Range911
import ProofLab.Erdos1011PriceN41S10A5L5Range913
import ProofLab.Erdos1011PriceN41S10A5L5Range915
import ProofLab.Erdos1011PriceN41S10A5L5Range917
import ProofLab.Erdos1011PriceN41S10A5L5Range918

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_62 {R J : Nat}
    (hR : 910 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 911
  · exact erdos1011PriceN41S10A5L5Range910 (by omega) hJ hsub
  ·
    by_cases h : R < 913
    · exact erdos1011PriceN41S10A5L5Range911 (by omega) hJ hsub
    ·
      by_cases h : R < 915
      · exact erdos1011PriceN41S10A5L5Range913 (by omega) hJ hsub
      ·
        by_cases h : R < 917
        · exact erdos1011PriceN41S10A5L5Range915 (by omega) hJ hsub
        ·
          by_cases h : R < 918
          · exact erdos1011PriceN41S10A5L5Range917 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range918 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_62

end ProofLab.Erdos1011N41
