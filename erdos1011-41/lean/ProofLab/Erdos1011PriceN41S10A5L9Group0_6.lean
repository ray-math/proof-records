import ProofLab.Erdos1011PriceN41S10A5L9Range238
import ProofLab.Erdos1011PriceN41S10A5L9Range241
import ProofLab.Erdos1011PriceN41S10A5L9Range245
import ProofLab.Erdos1011PriceN41S10A5L9Range247
import ProofLab.Erdos1011PriceN41S10A5L9Range250
import ProofLab.Erdos1011PriceN41S10A5L9Range252

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_6 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 241
  · exact erdos1011PriceN41S10A5L9Range238 (by omega) hJ hsub
  ·
    by_cases h : R < 245
    · exact erdos1011PriceN41S10A5L9Range241 (by omega) hJ hsub
    ·
      by_cases h : R < 247
      · exact erdos1011PriceN41S10A5L9Range245 (by omega) hJ hsub
      ·
        by_cases h : R < 250
        · exact erdos1011PriceN41S10A5L9Range247 (by omega) hJ hsub
        ·
          by_cases h : R < 252
          · exact erdos1011PriceN41S10A5L9Range250 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range252 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_6

end ProofLab.Erdos1011N41
