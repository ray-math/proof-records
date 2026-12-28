import ProofLab.Erdos1011PriceN41S10A5L9Range683
import ProofLab.Erdos1011PriceN41S10A5L9Range685
import ProofLab.Erdos1011PriceN41S10A5L9Range686
import ProofLab.Erdos1011PriceN41S10A5L9Range687
import ProofLab.Erdos1011PriceN41S10A5L9Range689
import ProofLab.Erdos1011PriceN41S10A5L9Range691

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_27 {R J : Nat}
    (hR : 683 ≤ R ∧ R < 693) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 685
  · exact erdos1011PriceN41S10A5L9Range683 (by omega) hJ hsub
  ·
    by_cases h : R < 686
    · exact erdos1011PriceN41S10A5L9Range685 (by omega) hJ hsub
    ·
      by_cases h : R < 687
      · exact erdos1011PriceN41S10A5L9Range686 (by omega) hJ hsub
      ·
        by_cases h : R < 689
        · exact erdos1011PriceN41S10A5L9Range687 (by omega) hJ hsub
        ·
          by_cases h : R < 691
          · exact erdos1011PriceN41S10A5L9Range689 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range691 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_27

end ProofLab.Erdos1011N41
