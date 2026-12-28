import ProofLab.Erdos1011PriceN41S10A5L7Range445
import ProofLab.Erdos1011PriceN41S10A5L7Range446
import ProofLab.Erdos1011PriceN41S10A5L7Range447
import ProofLab.Erdos1011PriceN41S10A5L7Range448
import ProofLab.Erdos1011PriceN41S10A5L7Range453
import ProofLab.Erdos1011PriceN41S10A5L7Range456

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_17 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 446
  · exact erdos1011PriceN41S10A5L7Range445 (by omega) hJ hsub
  ·
    by_cases h : R < 447
    · exact erdos1011PriceN41S10A5L7Range446 (by omega) hJ hsub
    ·
      by_cases h : R < 448
      · exact erdos1011PriceN41S10A5L7Range447 (by omega) hJ hsub
      ·
        by_cases h : R < 453
        · exact erdos1011PriceN41S10A5L7Range448 (by omega) hJ hsub
        ·
          by_cases h : R < 456
          · exact erdos1011PriceN41S10A5L7Range453 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range456 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_17

end ProofLab.Erdos1011N41
