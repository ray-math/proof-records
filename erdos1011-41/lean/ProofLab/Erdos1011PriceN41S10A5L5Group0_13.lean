import ProofLab.Erdos1011PriceN41S10A5L5Range351
import ProofLab.Erdos1011PriceN41S10A5L5Range355
import ProofLab.Erdos1011PriceN41S10A5L5Range358
import ProofLab.Erdos1011PriceN41S10A5L5Range361
import ProofLab.Erdos1011PriceN41S10A5L5Range363
import ProofLab.Erdos1011PriceN41S10A5L5Range365

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_13 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 355
  · exact erdos1011PriceN41S10A5L5Range351 (by omega) hJ hsub
  ·
    by_cases h : R < 358
    · exact erdos1011PriceN41S10A5L5Range355 (by omega) hJ hsub
    ·
      by_cases h : R < 361
      · exact erdos1011PriceN41S10A5L5Range358 (by omega) hJ hsub
      ·
        by_cases h : R < 363
        · exact erdos1011PriceN41S10A5L5Range361 (by omega) hJ hsub
        ·
          by_cases h : R < 365
          · exact erdos1011PriceN41S10A5L5Range363 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range365 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_13

end ProofLab.Erdos1011N41
