import ProofLab.Erdos1011PriceN41S10A5L9Range476
import ProofLab.Erdos1011PriceN41S10A5L9Range478
import ProofLab.Erdos1011PriceN41S10A5L9Range479
import ProofLab.Erdos1011PriceN41S10A5L9Range482
import ProofLab.Erdos1011PriceN41S10A5L9Range486
import ProofLab.Erdos1011PriceN41S10A5L9Range489

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_16 {R J : Nat}
    (hR : 476 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 478
  · exact erdos1011PriceN41S10A5L9Range476 (by omega) hJ hsub
  ·
    by_cases h : R < 479
    · exact erdos1011PriceN41S10A5L9Range478 (by omega) hJ hsub
    ·
      by_cases h : R < 482
      · exact erdos1011PriceN41S10A5L9Range479 (by omega) hJ hsub
      ·
        by_cases h : R < 486
        · exact erdos1011PriceN41S10A5L9Range482 (by omega) hJ hsub
        ·
          by_cases h : R < 489
          · exact erdos1011PriceN41S10A5L9Range486 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range489 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_16

end ProofLab.Erdos1011N41
