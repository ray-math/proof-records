import ProofLab.Erdos1011PriceN41S10A5L5Range725
import ProofLab.Erdos1011PriceN41S10A5L5Range726
import ProofLab.Erdos1011PriceN41S10A5L5Range727
import ProofLab.Erdos1011PriceN41S10A5L5Range728
import ProofLab.Erdos1011PriceN41S10A5L5Range730
import ProofLab.Erdos1011PriceN41S10A5L5Range731

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_42 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 732) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 726
  · exact erdos1011PriceN41S10A5L5Range725 (by omega) hJ hsub
  ·
    by_cases h : R < 727
    · exact erdos1011PriceN41S10A5L5Range726 (by omega) hJ hsub
    ·
      by_cases h : R < 728
      · exact erdos1011PriceN41S10A5L5Range727 (by omega) hJ hsub
      ·
        by_cases h : R < 730
        · exact erdos1011PriceN41S10A5L5Range728 (by omega) hJ hsub
        ·
          by_cases h : R < 731
          · exact erdos1011PriceN41S10A5L5Range730 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range731 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_42

end ProofLab.Erdos1011N41
