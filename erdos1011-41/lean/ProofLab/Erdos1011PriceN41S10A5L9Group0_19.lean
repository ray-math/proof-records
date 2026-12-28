import ProofLab.Erdos1011PriceN41S10A5L9Range511
import ProofLab.Erdos1011PriceN41S10A5L9Range514
import ProofLab.Erdos1011PriceN41S10A5L9Range526
import ProofLab.Erdos1011PriceN41S10A5L9Range534
import ProofLab.Erdos1011PriceN41S10A5L9Range540
import ProofLab.Erdos1011PriceN41S10A5L9Range546

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_19 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 553) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 514
  · exact erdos1011PriceN41S10A5L9Range511 (by omega) hJ hsub
  ·
    by_cases h : R < 526
    · exact erdos1011PriceN41S10A5L9Range514 (by omega) hJ hsub
    ·
      by_cases h : R < 534
      · exact erdos1011PriceN41S10A5L9Range526 (by omega) hJ hsub
      ·
        by_cases h : R < 540
        · exact erdos1011PriceN41S10A5L9Range534 (by omega) hJ hsub
        ·
          by_cases h : R < 546
          · exact erdos1011PriceN41S10A5L9Range540 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range546 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_19

end ProofLab.Erdos1011N41
