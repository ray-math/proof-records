import ProofLab.Erdos1011PriceN41S10A5L7Range501
import ProofLab.Erdos1011PriceN41S10A5L7Range502
import ProofLab.Erdos1011PriceN41S10A5L7Range503
import ProofLab.Erdos1011PriceN41S10A5L7Range504
import ProofLab.Erdos1011PriceN41S10A5L7Range505
import ProofLab.Erdos1011PriceN41S10A5L7Range506

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_23 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 502
  · exact erdos1011PriceN41S10A5L7Range501 (by omega) hJ hsub
  ·
    by_cases h : R < 503
    · exact erdos1011PriceN41S10A5L7Range502 (by omega) hJ hsub
    ·
      by_cases h : R < 504
      · exact erdos1011PriceN41S10A5L7Range503 (by omega) hJ hsub
      ·
        by_cases h : R < 505
        · exact erdos1011PriceN41S10A5L7Range504 (by omega) hJ hsub
        ·
          by_cases h : R < 506
          · exact erdos1011PriceN41S10A5L7Range505 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range506 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_23

end ProofLab.Erdos1011N41
