import ProofLab.Erdos1011PriceN41S10A5L9Range799
import ProofLab.Erdos1011PriceN41S10A5L9Range803
import ProofLab.Erdos1011PriceN41S10A5L9Range807
import ProofLab.Erdos1011PriceN41S10A5L9Range810
import ProofLab.Erdos1011PriceN41S10A5L9Range812
import ProofLab.Erdos1011PriceN41S10A5L9Range814

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_37 {R J : Nat}
    (hR : 799 ≤ R ∧ R < 815) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 803
  · exact erdos1011PriceN41S10A5L9Range799 (by omega) hJ hsub
  ·
    by_cases h : R < 807
    · exact erdos1011PriceN41S10A5L9Range803 (by omega) hJ hsub
    ·
      by_cases h : R < 810
      · exact erdos1011PriceN41S10A5L9Range807 (by omega) hJ hsub
      ·
        by_cases h : R < 812
        · exact erdos1011PriceN41S10A5L9Range810 (by omega) hJ hsub
        ·
          by_cases h : R < 814
          · exact erdos1011PriceN41S10A5L9Range812 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range814 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_37

end ProofLab.Erdos1011N41
