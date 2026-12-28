import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange982
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange983
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange984
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange985
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange986
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange987

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_65 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 983
  · exact erdos1011PriceN41S10A6L7EdgeRange982 (by omega) hJ hsub
  ·
    by_cases h : R < 984
    · exact erdos1011PriceN41S10A6L7EdgeRange983 (by omega) hJ hsub
    ·
      by_cases h : R < 985
      · exact erdos1011PriceN41S10A6L7EdgeRange984 (by omega) hJ hsub
      ·
        by_cases h : R < 986
        · exact erdos1011PriceN41S10A6L7EdgeRange985 (by omega) hJ hsub
        ·
          by_cases h : R < 987
          · exact erdos1011PriceN41S10A6L7EdgeRange986 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange987 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_65

end ProofLab.Erdos1011N41
