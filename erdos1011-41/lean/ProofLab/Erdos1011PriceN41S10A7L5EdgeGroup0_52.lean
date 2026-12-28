import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange826
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange827
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange828
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange829
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange830
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange831

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_52 {R J : Nat}
    (hR : 826 ≤ R ∧ R < 832) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 827
  · exact erdos1011PriceN41S10A7L5EdgeRange826 (by omega) hJ hsub
  ·
    by_cases h : R < 828
    · exact erdos1011PriceN41S10A7L5EdgeRange827 (by omega) hJ hsub
    ·
      by_cases h : R < 829
      · exact erdos1011PriceN41S10A7L5EdgeRange828 (by omega) hJ hsub
      ·
        by_cases h : R < 830
        · exact erdos1011PriceN41S10A7L5EdgeRange829 (by omega) hJ hsub
        ·
          by_cases h : R < 831
          · exact erdos1011PriceN41S10A7L5EdgeRange830 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange831 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_52

end ProofLab.Erdos1011N41
