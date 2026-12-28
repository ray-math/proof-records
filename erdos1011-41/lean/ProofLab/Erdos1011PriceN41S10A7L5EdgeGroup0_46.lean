import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange754
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange755
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange756
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange757
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange758
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange759

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_46 {R J : Nat}
    (hR : 754 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 755
  · exact erdos1011PriceN41S10A7L5EdgeRange754 (by omega) hJ hsub
  ·
    by_cases h : R < 756
    · exact erdos1011PriceN41S10A7L5EdgeRange755 (by omega) hJ hsub
    ·
      by_cases h : R < 757
      · exact erdos1011PriceN41S10A7L5EdgeRange756 (by omega) hJ hsub
      ·
        by_cases h : R < 758
        · exact erdos1011PriceN41S10A7L5EdgeRange757 (by omega) hJ hsub
        ·
          by_cases h : R < 759
          · exact erdos1011PriceN41S10A7L5EdgeRange758 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange759 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_46

end ProofLab.Erdos1011N41
