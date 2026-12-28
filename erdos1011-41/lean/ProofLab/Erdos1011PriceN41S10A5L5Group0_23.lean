import ProofLab.Erdos1011PriceN41S10A5L5Range471
import ProofLab.Erdos1011PriceN41S10A5L5Range472
import ProofLab.Erdos1011PriceN41S10A5L5Range474
import ProofLab.Erdos1011PriceN41S10A5L5Range475
import ProofLab.Erdos1011PriceN41S10A5L5Range476
import ProofLab.Erdos1011PriceN41S10A5L5Range477

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_23 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 472
  · exact erdos1011PriceN41S10A5L5Range471 (by omega) hJ hsub
  ·
    by_cases h : R < 474
    · exact erdos1011PriceN41S10A5L5Range472 (by omega) hJ hsub
    ·
      by_cases h : R < 475
      · exact erdos1011PriceN41S10A5L5Range474 (by omega) hJ hsub
      ·
        by_cases h : R < 476
        · exact erdos1011PriceN41S10A5L5Range475 (by omega) hJ hsub
        ·
          by_cases h : R < 477
          · exact erdos1011PriceN41S10A5L5Range476 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range477 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_23

end ProofLab.Erdos1011N41
