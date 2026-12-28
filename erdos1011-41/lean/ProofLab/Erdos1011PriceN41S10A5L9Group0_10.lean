import ProofLab.Erdos1011PriceN41S10A5L9Range349
import ProofLab.Erdos1011PriceN41S10A5L9Range351
import ProofLab.Erdos1011PriceN41S10A5L9Range356
import ProofLab.Erdos1011PriceN41S10A5L9Range361
import ProofLab.Erdos1011PriceN41S10A5L9Range364
import ProofLab.Erdos1011PriceN41S10A5L9Range367

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_10 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 371) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 351
  · exact erdos1011PriceN41S10A5L9Range349 (by omega) hJ hsub
  ·
    by_cases h : R < 356
    · exact erdos1011PriceN41S10A5L9Range351 (by omega) hJ hsub
    ·
      by_cases h : R < 361
      · exact erdos1011PriceN41S10A5L9Range356 (by omega) hJ hsub
      ·
        by_cases h : R < 364
        · exact erdos1011PriceN41S10A5L9Range361 (by omega) hJ hsub
        ·
          by_cases h : R < 367
          · exact erdos1011PriceN41S10A5L9Range364 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range367 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_10

end ProofLab.Erdos1011N41
