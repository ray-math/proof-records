import ProofLab.Erdos1011PriceN41S10A5L9Range829
import ProofLab.Erdos1011PriceN41S10A5L9Range830
import ProofLab.Erdos1011PriceN41S10A5L9Range831
import ProofLab.Erdos1011PriceN41S10A5L9Range833
import ProofLab.Erdos1011PriceN41S10A5L9Range837
import ProofLab.Erdos1011PriceN41S10A5L9Range840

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_39 {R J : Nat}
    (hR : 829 ≤ R ∧ R < 843) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 830
  · exact erdos1011PriceN41S10A5L9Range829 (by omega) hJ hsub
  ·
    by_cases h : R < 831
    · exact erdos1011PriceN41S10A5L9Range830 (by omega) hJ hsub
    ·
      by_cases h : R < 833
      · exact erdos1011PriceN41S10A5L9Range831 (by omega) hJ hsub
      ·
        by_cases h : R < 837
        · exact erdos1011PriceN41S10A5L9Range833 (by omega) hJ hsub
        ·
          by_cases h : R < 840
          · exact erdos1011PriceN41S10A5L9Range837 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range840 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_39

end ProofLab.Erdos1011N41
