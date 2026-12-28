import ProofLab.Erdos1011PriceN41S10A4L5Range175
import ProofLab.Erdos1011PriceN41S10A4L5Range179
import ProofLab.Erdos1011PriceN41S10A4L5Range183
import ProofLab.Erdos1011PriceN41S10A4L5Range186
import ProofLab.Erdos1011PriceN41S10A4L5Range189
import ProofLab.Erdos1011PriceN41S10A4L5Range191

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_4 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 179
  · exact erdos1011PriceN41S10A4L5Range175 (by omega) hJ hsub
  ·
    by_cases h : R < 183
    · exact erdos1011PriceN41S10A4L5Range179 (by omega) hJ hsub
    ·
      by_cases h : R < 186
      · exact erdos1011PriceN41S10A4L5Range183 (by omega) hJ hsub
      ·
        by_cases h : R < 189
        · exact erdos1011PriceN41S10A4L5Range186 (by omega) hJ hsub
        ·
          by_cases h : R < 191
          · exact erdos1011PriceN41S10A4L5Range189 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range191 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_4

end ProofLab.Erdos1011N41
