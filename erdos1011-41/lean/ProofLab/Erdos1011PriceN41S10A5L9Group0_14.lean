import ProofLab.Erdos1011PriceN41S10A5L9Range439
import ProofLab.Erdos1011PriceN41S10A5L9Range442
import ProofLab.Erdos1011PriceN41S10A5L9Range444
import ProofLab.Erdos1011PriceN41S10A5L9Range446
import ProofLab.Erdos1011PriceN41S10A5L9Range447
import ProofLab.Erdos1011PriceN41S10A5L9Range451

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_14 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 442
  · exact erdos1011PriceN41S10A5L9Range439 (by omega) hJ hsub
  ·
    by_cases h : R < 444
    · exact erdos1011PriceN41S10A5L9Range442 (by omega) hJ hsub
    ·
      by_cases h : R < 446
      · exact erdos1011PriceN41S10A5L9Range444 (by omega) hJ hsub
      ·
        by_cases h : R < 447
        · exact erdos1011PriceN41S10A5L9Range446 (by omega) hJ hsub
        ·
          by_cases h : R < 451
          · exact erdos1011PriceN41S10A5L9Range447 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range451 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_14

end ProofLab.Erdos1011N41
