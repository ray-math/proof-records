import ProofLab.Erdos1011PriceN41S10A5L5Range136
import ProofLab.Erdos1011PriceN41S10A5L5Range146
import ProofLab.Erdos1011PriceN41S10A5L5Range154
import ProofLab.Erdos1011PriceN41S10A5L5Range159
import ProofLab.Erdos1011PriceN41S10A5L5Range166
import ProofLab.Erdos1011PriceN41S10A5L5Range171

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_3 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 146
  · exact erdos1011PriceN41S10A5L5Range136 (by omega) hJ hsub
  ·
    by_cases h : R < 154
    · exact erdos1011PriceN41S10A5L5Range146 (by omega) hJ hsub
    ·
      by_cases h : R < 159
      · exact erdos1011PriceN41S10A5L5Range154 (by omega) hJ hsub
      ·
        by_cases h : R < 166
        · exact erdos1011PriceN41S10A5L5Range159 (by omega) hJ hsub
        ·
          by_cases h : R < 171
          · exact erdos1011PriceN41S10A5L5Range166 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range171 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_3

end ProofLab.Erdos1011N41
