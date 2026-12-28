import ProofLab.Erdos1011PriceN41S10A5L9Range618
import ProofLab.Erdos1011PriceN41S10A5L9Range621
import ProofLab.Erdos1011PriceN41S10A5L9Range623
import ProofLab.Erdos1011PriceN41S10A5L9Range626
import ProofLab.Erdos1011PriceN41S10A5L9Range629
import ProofLab.Erdos1011PriceN41S10A5L9Range631

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_23 {R J : Nat}
    (hR : 618 ≤ R ∧ R < 633) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 621
  · exact erdos1011PriceN41S10A5L9Range618 (by omega) hJ hsub
  ·
    by_cases h : R < 623
    · exact erdos1011PriceN41S10A5L9Range621 (by omega) hJ hsub
    ·
      by_cases h : R < 626
      · exact erdos1011PriceN41S10A5L9Range623 (by omega) hJ hsub
      ·
        by_cases h : R < 629
        · exact erdos1011PriceN41S10A5L9Range626 (by omega) hJ hsub
        ·
          by_cases h : R < 631
          · exact erdos1011PriceN41S10A5L9Range629 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range631 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_23

end ProofLab.Erdos1011N41
