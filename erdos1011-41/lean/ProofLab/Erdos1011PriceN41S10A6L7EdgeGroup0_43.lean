import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange791
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange794
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange797
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange799
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange802
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange805

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_43 {R J : Nat}
    (hR : 791 ≤ R ∧ R < 807) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 794
  · exact erdos1011PriceN41S10A6L7EdgeRange791 (by omega) hJ hsub
  ·
    by_cases h : R < 797
    · exact erdos1011PriceN41S10A6L7EdgeRange794 (by omega) hJ hsub
    ·
      by_cases h : R < 799
      · exact erdos1011PriceN41S10A6L7EdgeRange797 (by omega) hJ hsub
      ·
        by_cases h : R < 802
        · exact erdos1011PriceN41S10A6L7EdgeRange799 (by omega) hJ hsub
        ·
          by_cases h : R < 805
          · exact erdos1011PriceN41S10A6L7EdgeRange802 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange805 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_43

end ProofLab.Erdos1011N41
