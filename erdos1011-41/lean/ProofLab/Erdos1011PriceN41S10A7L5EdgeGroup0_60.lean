import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange890
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange891
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange892
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange893
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange894
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange895

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_60 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 891
  · exact erdos1011PriceN41S10A7L5EdgeRange890 (by omega) hJ hsub
  ·
    by_cases h : R < 892
    · exact erdos1011PriceN41S10A7L5EdgeRange891 (by omega) hJ hsub
    ·
      by_cases h : R < 893
      · exact erdos1011PriceN41S10A7L5EdgeRange892 (by omega) hJ hsub
      ·
        by_cases h : R < 894
        · exact erdos1011PriceN41S10A7L5EdgeRange893 (by omega) hJ hsub
        ·
          by_cases h : R < 895
          · exact erdos1011PriceN41S10A7L5EdgeRange894 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange895 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_60

end ProofLab.Erdos1011N41
