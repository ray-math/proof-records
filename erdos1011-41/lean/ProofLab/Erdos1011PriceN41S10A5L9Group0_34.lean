import ProofLab.Erdos1011PriceN41S10A5L9Range755
import ProofLab.Erdos1011PriceN41S10A5L9Range757
import ProofLab.Erdos1011PriceN41S10A5L9Range758
import ProofLab.Erdos1011PriceN41S10A5L9Range759
import ProofLab.Erdos1011PriceN41S10A5L9Range760
import ProofLab.Erdos1011PriceN41S10A5L9Range762

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_34 {R J : Nat}
    (hR : 755 ≤ R ∧ R < 763) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 757
  · exact erdos1011PriceN41S10A5L9Range755 (by omega) hJ hsub
  ·
    by_cases h : R < 758
    · exact erdos1011PriceN41S10A5L9Range757 (by omega) hJ hsub
    ·
      by_cases h : R < 759
      · exact erdos1011PriceN41S10A5L9Range758 (by omega) hJ hsub
      ·
        by_cases h : R < 760
        · exact erdos1011PriceN41S10A5L9Range759 (by omega) hJ hsub
        ·
          by_cases h : R < 762
          · exact erdos1011PriceN41S10A5L9Range760 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range762 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_34

end ProofLab.Erdos1011N41
