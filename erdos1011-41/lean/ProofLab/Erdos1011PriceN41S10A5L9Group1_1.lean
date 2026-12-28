import ProofLab.Erdos1011PriceN41S10A5L9Group0_6
import ProofLab.Erdos1011PriceN41S10A5L9Group0_7
import ProofLab.Erdos1011PriceN41S10A5L9Group0_8
import ProofLab.Erdos1011PriceN41S10A5L9Group0_9
import ProofLab.Erdos1011PriceN41S10A5L9Group0_10
import ProofLab.Erdos1011PriceN41S10A5L9Group0_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group1_1 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 389) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 254
  · exact erdos1011PriceN41S10A5L9Group0_6 (by omega) hJ hsub
  ·
    by_cases h : R < 298
    · exact erdos1011PriceN41S10A5L9Group0_7 (by omega) hJ hsub
    ·
      by_cases h : R < 323
      · exact erdos1011PriceN41S10A5L9Group0_8 (by omega) hJ hsub
      ·
        by_cases h : R < 349
        · exact erdos1011PriceN41S10A5L9Group0_9 (by omega) hJ hsub
        ·
          by_cases h : R < 371
          · exact erdos1011PriceN41S10A5L9Group0_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Group0_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group1_1

end ProofLab.Erdos1011N41
