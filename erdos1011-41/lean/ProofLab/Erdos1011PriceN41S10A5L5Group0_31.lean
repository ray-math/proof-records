import ProofLab.Erdos1011PriceN41S10A5L5Range577
import ProofLab.Erdos1011PriceN41S10A5L5Range584
import ProofLab.Erdos1011PriceN41S10A5L5Range589
import ProofLab.Erdos1011PriceN41S10A5L5Range593
import ProofLab.Erdos1011PriceN41S10A5L5Range597
import ProofLab.Erdos1011PriceN41S10A5L5Range600

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_31 {R J : Nat}
    (hR : 577 ≤ R ∧ R < 603) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 584
  · exact erdos1011PriceN41S10A5L5Range577 (by omega) hJ hsub
  ·
    by_cases h : R < 589
    · exact erdos1011PriceN41S10A5L5Range584 (by omega) hJ hsub
    ·
      by_cases h : R < 593
      · exact erdos1011PriceN41S10A5L5Range589 (by omega) hJ hsub
      ·
        by_cases h : R < 597
        · exact erdos1011PriceN41S10A5L5Range593 (by omega) hJ hsub
        ·
          by_cases h : R < 600
          · exact erdos1011PriceN41S10A5L5Range597 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range600 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_31

end ProofLab.Erdos1011N41
