import ProofLab.Erdos1011PriceN41S10A4L9Range156
import ProofLab.Erdos1011PriceN41S10A4L9Range162
import ProofLab.Erdos1011PriceN41S10A4L9Range169
import ProofLab.Erdos1011PriceN41S10A4L9Range173
import ProofLab.Erdos1011PriceN41S10A4L9Range177
import ProofLab.Erdos1011PriceN41S10A4L9Range182

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_3 {R J : Nat}
    (hR : 156 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 162
  · exact erdos1011PriceN41S10A4L9Range156 (by omega) hJ hsub
  ·
    by_cases h : R < 169
    · exact erdos1011PriceN41S10A4L9Range162 (by omega) hJ hsub
    ·
      by_cases h : R < 173
      · exact erdos1011PriceN41S10A4L9Range169 (by omega) hJ hsub
      ·
        by_cases h : R < 177
        · exact erdos1011PriceN41S10A4L9Range173 (by omega) hJ hsub
        ·
          by_cases h : R < 182
          · exact erdos1011PriceN41S10A4L9Range177 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range182 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_3

end ProofLab.Erdos1011N41
