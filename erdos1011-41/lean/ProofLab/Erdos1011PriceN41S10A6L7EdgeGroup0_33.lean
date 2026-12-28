import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange689
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange691
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange693
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange694
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange695
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange697

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_33 {R J : Nat}
    (hR : 689 ≤ R ∧ R < 699) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 691
  · exact erdos1011PriceN41S10A6L7EdgeRange689 (by omega) hJ hsub
  ·
    by_cases h : R < 693
    · exact erdos1011PriceN41S10A6L7EdgeRange691 (by omega) hJ hsub
    ·
      by_cases h : R < 694
      · exact erdos1011PriceN41S10A6L7EdgeRange693 (by omega) hJ hsub
      ·
        by_cases h : R < 695
        · exact erdos1011PriceN41S10A6L7EdgeRange694 (by omega) hJ hsub
        ·
          by_cases h : R < 697
          · exact erdos1011PriceN41S10A6L7EdgeRange695 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange697 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_33

end ProofLab.Erdos1011N41
