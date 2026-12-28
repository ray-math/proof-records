import ProofLab.Erdos1011PriceN41S10A4L9Range186
import ProofLab.Erdos1011PriceN41S10A4L9Range189
import ProofLab.Erdos1011PriceN41S10A4L9Range191
import ProofLab.Erdos1011PriceN41S10A4L9Range198
import ProofLab.Erdos1011PriceN41S10A4L9Range205
import ProofLab.Erdos1011PriceN41S10A4L9Range210

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_4 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 189
  · exact erdos1011PriceN41S10A4L9Range186 (by omega) hJ hsub
  ·
    by_cases h : R < 191
    · exact erdos1011PriceN41S10A4L9Range189 (by omega) hJ hsub
    ·
      by_cases h : R < 198
      · exact erdos1011PriceN41S10A4L9Range191 (by omega) hJ hsub
      ·
        by_cases h : R < 205
        · exact erdos1011PriceN41S10A4L9Range198 (by omega) hJ hsub
        ·
          by_cases h : R < 210
          · exact erdos1011PriceN41S10A4L9Range205 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range210 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_4

end ProofLab.Erdos1011N41
