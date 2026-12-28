import ProofLab.Erdos1011PriceN41S10A5L5Range462
import ProofLab.Erdos1011PriceN41S10A5L5Range463
import ProofLab.Erdos1011PriceN41S10A5L5Range465
import ProofLab.Erdos1011PriceN41S10A5L5Range467
import ProofLab.Erdos1011PriceN41S10A5L5Range469
import ProofLab.Erdos1011PriceN41S10A5L5Range470

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_22 {R J : Nat}
    (hR : 462 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 463
  · exact erdos1011PriceN41S10A5L5Range462 (by omega) hJ hsub
  ·
    by_cases h : R < 465
    · exact erdos1011PriceN41S10A5L5Range463 (by omega) hJ hsub
    ·
      by_cases h : R < 467
      · exact erdos1011PriceN41S10A5L5Range465 (by omega) hJ hsub
      ·
        by_cases h : R < 469
        · exact erdos1011PriceN41S10A5L5Range467 (by omega) hJ hsub
        ·
          by_cases h : R < 470
          · exact erdos1011PriceN41S10A5L5Range469 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range470 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_22

end ProofLab.Erdos1011N41
