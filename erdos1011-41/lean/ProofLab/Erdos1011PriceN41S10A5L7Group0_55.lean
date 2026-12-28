import ProofLab.Erdos1011PriceN41S10A5L7Range909
import ProofLab.Erdos1011PriceN41S10A5L7Range910
import ProofLab.Erdos1011PriceN41S10A5L7Range911
import ProofLab.Erdos1011PriceN41S10A5L7Range913
import ProofLab.Erdos1011PriceN41S10A5L7Range915
import ProofLab.Erdos1011PriceN41S10A5L7Range917

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_55 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 918) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 910
  · exact erdos1011PriceN41S10A5L7Range909 (by omega) hJ hsub
  ·
    by_cases h : R < 911
    · exact erdos1011PriceN41S10A5L7Range910 (by omega) hJ hsub
    ·
      by_cases h : R < 913
      · exact erdos1011PriceN41S10A5L7Range911 (by omega) hJ hsub
      ·
        by_cases h : R < 915
        · exact erdos1011PriceN41S10A5L7Range913 (by omega) hJ hsub
        ·
          by_cases h : R < 917
          · exact erdos1011PriceN41S10A5L7Range915 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range917 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_55

end ProofLab.Erdos1011N41
