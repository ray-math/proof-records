import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange827
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange828
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange829
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange830
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange831
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange832

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_46 {R J : Nat}
    (hR : 827 ≤ R ∧ R < 837) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 828
  · exact erdos1011PriceN41S10A6L7EdgeRange827 (by omega) hJ hsub
  ·
    by_cases h : R < 829
    · exact erdos1011PriceN41S10A6L7EdgeRange828 (by omega) hJ hsub
    ·
      by_cases h : R < 830
      · exact erdos1011PriceN41S10A6L7EdgeRange829 (by omega) hJ hsub
      ·
        by_cases h : R < 831
        · exact erdos1011PriceN41S10A6L7EdgeRange830 (by omega) hJ hsub
        ·
          by_cases h : R < 832
          · exact erdos1011PriceN41S10A6L7EdgeRange831 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange832 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_46

end ProofLab.Erdos1011N41
