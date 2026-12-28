import ProofLab.Erdos1011PriceN41S10A5L5Range1012
import ProofLab.Erdos1011PriceN41S10A5L5Range1013
import ProofLab.Erdos1011PriceN41S10A5L5Range1014
import ProofLab.Erdos1011PriceN41S10A5L5Range1015
import ProofLab.Erdos1011PriceN41S10A5L5Range1016
import ProofLab.Erdos1011PriceN41S10A5L5Range1017

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_77 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 1013
  · exact erdos1011PriceN41S10A5L5Range1012 (by omega) hJ hsub
  ·
    by_cases h : R < 1014
    · exact erdos1011PriceN41S10A5L5Range1013 (by omega) hJ hsub
    ·
      by_cases h : R < 1015
      · exact erdos1011PriceN41S10A5L5Range1014 (by omega) hJ hsub
      ·
        by_cases h : R < 1016
        · exact erdos1011PriceN41S10A5L5Range1015 (by omega) hJ hsub
        ·
          by_cases h : R < 1017
          · exact erdos1011PriceN41S10A5L5Range1016 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range1017 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_77

end ProofLab.Erdos1011N41
