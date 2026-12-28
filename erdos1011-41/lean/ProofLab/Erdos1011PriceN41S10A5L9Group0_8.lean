import ProofLab.Erdos1011PriceN41S10A5L9Range298
import ProofLab.Erdos1011PriceN41S10A5L9Range302
import ProofLab.Erdos1011PriceN41S10A5L9Range307
import ProofLab.Erdos1011PriceN41S10A5L9Range311
import ProofLab.Erdos1011PriceN41S10A5L9Range315
import ProofLab.Erdos1011PriceN41S10A5L9Range318

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_8 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 323) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 302
  · exact erdos1011PriceN41S10A5L9Range298 (by omega) hJ hsub
  ·
    by_cases h : R < 307
    · exact erdos1011PriceN41S10A5L9Range302 (by omega) hJ hsub
    ·
      by_cases h : R < 311
      · exact erdos1011PriceN41S10A5L9Range307 (by omega) hJ hsub
      ·
        by_cases h : R < 315
        · exact erdos1011PriceN41S10A5L9Range311 (by omega) hJ hsub
        ·
          by_cases h : R < 318
          · exact erdos1011PriceN41S10A5L9Range315 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range318 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_8

end ProofLab.Erdos1011N41
