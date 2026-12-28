import ProofLab.Erdos1011PriceN41S10A5L9Range254
import ProofLab.Erdos1011PriceN41S10A5L9Range255
import ProofLab.Erdos1011PriceN41S10A5L9Range263
import ProofLab.Erdos1011PriceN41S10A5L9Range275
import ProofLab.Erdos1011PriceN41S10A5L9Range283
import ProofLab.Erdos1011PriceN41S10A5L9Range290

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_7 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 255
  · exact erdos1011PriceN41S10A5L9Range254 (by omega) hJ hsub
  ·
    by_cases h : R < 263
    · exact erdos1011PriceN41S10A5L9Range255 (by omega) hJ hsub
    ·
      by_cases h : R < 275
      · exact erdos1011PriceN41S10A5L9Range263 (by omega) hJ hsub
      ·
        by_cases h : R < 283
        · exact erdos1011PriceN41S10A5L9Range275 (by omega) hJ hsub
        ·
          by_cases h : R < 290
          · exact erdos1011PriceN41S10A5L9Range283 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range290 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_7

end ProofLab.Erdos1011N41
