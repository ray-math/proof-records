import ProofLab.Erdos1011PriceN41S10A4L5Range619
import ProofLab.Erdos1011PriceN41S10A4L5Range621
import ProofLab.Erdos1011PriceN41S10A4L5Range622
import ProofLab.Erdos1011PriceN41S10A4L5Range623
import ProofLab.Erdos1011PriceN41S10A4L5Range625
import ProofLab.Erdos1011PriceN41S10A4L5Range627

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_33 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 621
  · exact erdos1011PriceN41S10A4L5Range619 (by omega) hJ hsub
  ·
    by_cases h : R < 622
    · exact erdos1011PriceN41S10A4L5Range621 (by omega) hJ hsub
    ·
      by_cases h : R < 623
      · exact erdos1011PriceN41S10A4L5Range622 (by omega) hJ hsub
      ·
        by_cases h : R < 625
        · exact erdos1011PriceN41S10A4L5Range623 (by omega) hJ hsub
        ·
          by_cases h : R < 627
          · exact erdos1011PriceN41S10A4L5Range625 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range627 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_33

end ProofLab.Erdos1011N41
