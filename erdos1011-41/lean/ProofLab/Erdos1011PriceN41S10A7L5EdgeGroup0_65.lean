import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange935
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange936
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange937
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange938
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange939
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange940

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_65 {R J : Nat}
    (hR : 935 ≤ R ∧ R < 941) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 936
  · exact erdos1011PriceN41S10A7L5EdgeRange935 (by omega) hJ hsub
  ·
    by_cases h : R < 937
    · exact erdos1011PriceN41S10A7L5EdgeRange936 (by omega) hJ hsub
    ·
      by_cases h : R < 938
      · exact erdos1011PriceN41S10A7L5EdgeRange937 (by omega) hJ hsub
      ·
        by_cases h : R < 939
        · exact erdos1011PriceN41S10A7L5EdgeRange938 (by omega) hJ hsub
        ·
          by_cases h : R < 940
          · exact erdos1011PriceN41S10A7L5EdgeRange939 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange940 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_65

end ProofLab.Erdos1011N41
