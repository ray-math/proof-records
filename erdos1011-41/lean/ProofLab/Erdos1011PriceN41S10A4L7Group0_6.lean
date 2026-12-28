import ProofLab.Erdos1011PriceN41S10A4L7Range238
import ProofLab.Erdos1011PriceN41S10A4L7Range241
import ProofLab.Erdos1011PriceN41S10A4L7Range245
import ProofLab.Erdos1011PriceN41S10A4L7Range247
import ProofLab.Erdos1011PriceN41S10A4L7Range249
import ProofLab.Erdos1011PriceN41S10A4L7Range251

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_6 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 241
  · exact erdos1011PriceN41S10A4L7Range238 (by omega) hJ hsub
  ·
    by_cases h : R < 245
    · exact erdos1011PriceN41S10A4L7Range241 (by omega) hJ hsub
    ·
      by_cases h : R < 247
      · exact erdos1011PriceN41S10A4L7Range245 (by omega) hJ hsub
      ·
        by_cases h : R < 249
        · exact erdos1011PriceN41S10A4L7Range247 (by omega) hJ hsub
        ·
          by_cases h : R < 251
          · exact erdos1011PriceN41S10A4L7Range249 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range251 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_6

end ProofLab.Erdos1011N41
