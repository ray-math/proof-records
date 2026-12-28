import ProofLab.Erdos1011PriceN41S10A5L7Range470
import ProofLab.Erdos1011PriceN41S10A5L7Range471
import ProofLab.Erdos1011PriceN41S10A5L7Range472
import ProofLab.Erdos1011PriceN41S10A5L7Range474
import ProofLab.Erdos1011PriceN41S10A5L7Range475
import ProofLab.Erdos1011PriceN41S10A5L7Range476

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_19 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 477) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 471
  · exact erdos1011PriceN41S10A5L7Range470 (by omega) hJ hsub
  ·
    by_cases h : R < 472
    · exact erdos1011PriceN41S10A5L7Range471 (by omega) hJ hsub
    ·
      by_cases h : R < 474
      · exact erdos1011PriceN41S10A5L7Range472 (by omega) hJ hsub
      ·
        by_cases h : R < 475
        · exact erdos1011PriceN41S10A5L7Range474 (by omega) hJ hsub
        ·
          by_cases h : R < 476
          · exact erdos1011PriceN41S10A5L7Range475 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range476 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_19

end ProofLab.Erdos1011N41
