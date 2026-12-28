import ProofLab.Erdos1011PriceN41S10A5L9Range503
import ProofLab.Erdos1011PriceN41S10A5L9Range505
import ProofLab.Erdos1011PriceN41S10A5L9Range507
import ProofLab.Erdos1011PriceN41S10A5L9Range508
import ProofLab.Erdos1011PriceN41S10A5L9Range509
import ProofLab.Erdos1011PriceN41S10A5L9Range510

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_18 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 505
  · exact erdos1011PriceN41S10A5L9Range503 (by omega) hJ hsub
  ·
    by_cases h : R < 507
    · exact erdos1011PriceN41S10A5L9Range505 (by omega) hJ hsub
    ·
      by_cases h : R < 508
      · exact erdos1011PriceN41S10A5L9Range507 (by omega) hJ hsub
      ·
        by_cases h : R < 509
        · exact erdos1011PriceN41S10A5L9Range508 (by omega) hJ hsub
        ·
          by_cases h : R < 510
          · exact erdos1011PriceN41S10A5L9Range509 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range510 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_18

end ProofLab.Erdos1011N41
