import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange895
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange896
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange901
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange903
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange905
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange907

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_54 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 909) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 896
  · exact erdos1011PriceN41S10A6L7EdgeRange895 (by omega) hJ hsub
  ·
    by_cases h : R < 901
    · exact erdos1011PriceN41S10A6L7EdgeRange896 (by omega) hJ hsub
    ·
      by_cases h : R < 903
      · exact erdos1011PriceN41S10A6L7EdgeRange901 (by omega) hJ hsub
      ·
        by_cases h : R < 905
        · exact erdos1011PriceN41S10A6L7EdgeRange903 (by omega) hJ hsub
        ·
          by_cases h : R < 907
          · exact erdos1011PriceN41S10A6L7EdgeRange905 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange907 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_54

end ProofLab.Erdos1011N41
