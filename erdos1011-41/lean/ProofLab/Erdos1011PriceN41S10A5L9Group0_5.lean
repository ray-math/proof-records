import ProofLab.Erdos1011PriceN41S10A5L9Range215
import ProofLab.Erdos1011PriceN41S10A5L9Range219
import ProofLab.Erdos1011PriceN41S10A5L9Range222
import ProofLab.Erdos1011PriceN41S10A5L9Range226
import ProofLab.Erdos1011PriceN41S10A5L9Range231
import ProofLab.Erdos1011PriceN41S10A5L9Range235

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_5 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 219
  · exact erdos1011PriceN41S10A5L9Range215 (by omega) hJ hsub
  ·
    by_cases h : R < 222
    · exact erdos1011PriceN41S10A5L9Range219 (by omega) hJ hsub
    ·
      by_cases h : R < 226
      · exact erdos1011PriceN41S10A5L9Range222 (by omega) hJ hsub
      ·
        by_cases h : R < 231
        · exact erdos1011PriceN41S10A5L9Range226 (by omega) hJ hsub
        ·
          by_cases h : R < 235
          · exact erdos1011PriceN41S10A5L9Range231 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range235 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_5

end ProofLab.Erdos1011N41
