import ProofLab.Erdos1011PriceN41S10A5L9Range418
import ProofLab.Erdos1011PriceN41S10A5L9Range423
import ProofLab.Erdos1011PriceN41S10A5L9Range427
import ProofLab.Erdos1011PriceN41S10A5L9Range430
import ProofLab.Erdos1011PriceN41S10A5L9Range433
import ProofLab.Erdos1011PriceN41S10A5L9Range437

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_13 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 423
  · exact erdos1011PriceN41S10A5L9Range418 (by omega) hJ hsub
  ·
    by_cases h : R < 427
    · exact erdos1011PriceN41S10A5L9Range423 (by omega) hJ hsub
    ·
      by_cases h : R < 430
      · exact erdos1011PriceN41S10A5L9Range427 (by omega) hJ hsub
      ·
        by_cases h : R < 433
        · exact erdos1011PriceN41S10A5L9Range430 (by omega) hJ hsub
        ·
          by_cases h : R < 437
          · exact erdos1011PriceN41S10A5L9Range433 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range437 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_13

end ProofLab.Erdos1011N41
