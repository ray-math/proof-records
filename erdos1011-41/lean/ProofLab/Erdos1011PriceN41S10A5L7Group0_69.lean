import ProofLab.Erdos1011PriceN41S10A5L7Range1007
import ProofLab.Erdos1011PriceN41S10A5L7Range1008
import ProofLab.Erdos1011PriceN41S10A5L7Range1009
import ProofLab.Erdos1011PriceN41S10A5L7Range1010
import ProofLab.Erdos1011PriceN41S10A5L7Range1011
import ProofLab.Erdos1011PriceN41S10A5L7Range1012

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_69 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 1008
  · exact erdos1011PriceN41S10A5L7Range1007 (by omega) hJ hsub
  ·
    by_cases h : R < 1009
    · exact erdos1011PriceN41S10A5L7Range1008 (by omega) hJ hsub
    ·
      by_cases h : R < 1010
      · exact erdos1011PriceN41S10A5L7Range1009 (by omega) hJ hsub
      ·
        by_cases h : R < 1011
        · exact erdos1011PriceN41S10A5L7Range1010 (by omega) hJ hsub
        ·
          by_cases h : R < 1012
          · exact erdos1011PriceN41S10A5L7Range1011 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range1012 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_69

end ProofLab.Erdos1011N41
