import ProofLab.Erdos1011PriceN41S10A4L7Range190
import ProofLab.Erdos1011PriceN41S10A4L7Range194
import ProofLab.Erdos1011PriceN41S10A4L7Range202
import ProofLab.Erdos1011PriceN41S10A4L7Range206
import ProofLab.Erdos1011PriceN41S10A4L7Range211
import ProofLab.Erdos1011PriceN41S10A4L7Range215

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_4 {R J : Nat}
    (hR : 190 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 194
  · exact erdos1011PriceN41S10A4L7Range190 (by omega) hJ hsub
  ·
    by_cases h : R < 202
    · exact erdos1011PriceN41S10A4L7Range194 (by omega) hJ hsub
    ·
      by_cases h : R < 206
      · exact erdos1011PriceN41S10A4L7Range202 (by omega) hJ hsub
      ·
        by_cases h : R < 211
        · exact erdos1011PriceN41S10A4L7Range206 (by omega) hJ hsub
        ·
          by_cases h : R < 215
          · exact erdos1011PriceN41S10A4L7Range211 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range215 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_4

end ProofLab.Erdos1011N41
