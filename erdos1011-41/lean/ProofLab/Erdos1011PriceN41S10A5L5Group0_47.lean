import ProofLab.Erdos1011PriceN41S10A5L5Range760
import ProofLab.Erdos1011PriceN41S10A5L5Range761
import ProofLab.Erdos1011PriceN41S10A5L5Range762
import ProofLab.Erdos1011PriceN41S10A5L5Range763
import ProofLab.Erdos1011PriceN41S10A5L5Range764
import ProofLab.Erdos1011PriceN41S10A5L5Range765

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_47 {R J : Nat}
    (hR : 760 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 761
  · exact erdos1011PriceN41S10A5L5Range760 (by omega) hJ hsub
  ·
    by_cases h : R < 762
    · exact erdos1011PriceN41S10A5L5Range761 (by omega) hJ hsub
    ·
      by_cases h : R < 763
      · exact erdos1011PriceN41S10A5L5Range762 (by omega) hJ hsub
      ·
        by_cases h : R < 764
        · exact erdos1011PriceN41S10A5L5Range763 (by omega) hJ hsub
        ·
          by_cases h : R < 765
          · exact erdos1011PriceN41S10A5L5Range764 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range765 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_47

end ProofLab.Erdos1011N41
