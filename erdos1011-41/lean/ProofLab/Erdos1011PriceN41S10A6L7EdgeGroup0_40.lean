import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange755
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange756
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange757
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange758
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange759
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange760

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_40 {R J : Nat}
    (hR : 755 ≤ R ∧ R < 761) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 756
  · exact erdos1011PriceN41S10A6L7EdgeRange755 (by omega) hJ hsub
  ·
    by_cases h : R < 757
    · exact erdos1011PriceN41S10A6L7EdgeRange756 (by omega) hJ hsub
    ·
      by_cases h : R < 758
      · exact erdos1011PriceN41S10A6L7EdgeRange757 (by omega) hJ hsub
      ·
        by_cases h : R < 759
        · exact erdos1011PriceN41S10A6L7EdgeRange758 (by omega) hJ hsub
        ·
          by_cases h : R < 760
          · exact erdos1011PriceN41S10A6L7EdgeRange759 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange760 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_40

end ProofLab.Erdos1011N41
