import ProofLab.Erdos1011PriceN41S10A5L7Range359
import ProofLab.Erdos1011PriceN41S10A5L7Range363
import ProofLab.Erdos1011PriceN41S10A5L7Range366
import ProofLab.Erdos1011PriceN41S10A5L7Range369
import ProofLab.Erdos1011PriceN41S10A5L7Range373
import ProofLab.Erdos1011PriceN41S10A5L7Range375

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_11 {R J : Nat}
    (hR : 359 ≤ R ∧ R < 377) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 363
  · exact erdos1011PriceN41S10A5L7Range359 (by omega) hJ hsub
  ·
    by_cases h : R < 366
    · exact erdos1011PriceN41S10A5L7Range363 (by omega) hJ hsub
    ·
      by_cases h : R < 369
      · exact erdos1011PriceN41S10A5L7Range366 (by omega) hJ hsub
      ·
        by_cases h : R < 373
        · exact erdos1011PriceN41S10A5L7Range369 (by omega) hJ hsub
        ·
          by_cases h : R < 375
          · exact erdos1011PriceN41S10A5L7Range373 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range375 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_11

end ProofLab.Erdos1011N41
