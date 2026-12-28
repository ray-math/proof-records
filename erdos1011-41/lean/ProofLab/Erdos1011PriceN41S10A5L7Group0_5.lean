import ProofLab.Erdos1011PriceN41S10A5L7Range218
import ProofLab.Erdos1011PriceN41S10A5L7Range221
import ProofLab.Erdos1011PriceN41S10A5L7Range223
import ProofLab.Erdos1011PriceN41S10A5L7Range227
import ProofLab.Erdos1011PriceN41S10A5L7Range231
import ProofLab.Erdos1011PriceN41S10A5L7Range235

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_5 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 221
  · exact erdos1011PriceN41S10A5L7Range218 (by omega) hJ hsub
  ·
    by_cases h : R < 223
    · exact erdos1011PriceN41S10A5L7Range221 (by omega) hJ hsub
    ·
      by_cases h : R < 227
      · exact erdos1011PriceN41S10A5L7Range223 (by omega) hJ hsub
      ·
        by_cases h : R < 231
        · exact erdos1011PriceN41S10A5L7Range227 (by omega) hJ hsub
        ·
          by_cases h : R < 235
          · exact erdos1011PriceN41S10A5L7Range231 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range235 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_5

end ProofLab.Erdos1011N41
