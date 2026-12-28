import ProofLab.Erdos1011PriceN41S10A5L5Range686
import ProofLab.Erdos1011PriceN41S10A5L5Range687
import ProofLab.Erdos1011PriceN41S10A5L5Range689
import ProofLab.Erdos1011PriceN41S10A5L5Range691
import ProofLab.Erdos1011PriceN41S10A5L5Range693
import ProofLab.Erdos1011PriceN41S10A5L5Range694

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_38 {R J : Nat}
    (hR : 686 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 687
  · exact erdos1011PriceN41S10A5L5Range686 (by omega) hJ hsub
  ·
    by_cases h : R < 689
    · exact erdos1011PriceN41S10A5L5Range687 (by omega) hJ hsub
    ·
      by_cases h : R < 691
      · exact erdos1011PriceN41S10A5L5Range689 (by omega) hJ hsub
      ·
        by_cases h : R < 693
        · exact erdos1011PriceN41S10A5L5Range691 (by omega) hJ hsub
        ·
          by_cases h : R < 694
          · exact erdos1011PriceN41S10A5L5Range693 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range694 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_38

end ProofLab.Erdos1011N41
