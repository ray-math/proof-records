import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange934
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange935
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange936
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange937
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange938
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange939

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_58 {R J : Nat}
    (hR : 934 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 935
  · exact erdos1011PriceN41S10A6L7EdgeRange934 (by omega) hJ hsub
  ·
    by_cases h : R < 936
    · exact erdos1011PriceN41S10A6L7EdgeRange935 (by omega) hJ hsub
    ·
      by_cases h : R < 937
      · exact erdos1011PriceN41S10A6L7EdgeRange936 (by omega) hJ hsub
      ·
        by_cases h : R < 938
        · exact erdos1011PriceN41S10A6L7EdgeRange937 (by omega) hJ hsub
        ·
          by_cases h : R < 939
          · exact erdos1011PriceN41S10A6L7EdgeRange938 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange939 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_58

end ProofLab.Erdos1011N41
