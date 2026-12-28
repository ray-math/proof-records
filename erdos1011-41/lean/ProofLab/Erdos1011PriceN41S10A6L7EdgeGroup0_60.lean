import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange947
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange948
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange949
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange950
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange951
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange952

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_60 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 953) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 948
  · exact erdos1011PriceN41S10A6L7EdgeRange947 (by omega) hJ hsub
  ·
    by_cases h : R < 949
    · exact erdos1011PriceN41S10A6L7EdgeRange948 (by omega) hJ hsub
    ·
      by_cases h : R < 950
      · exact erdos1011PriceN41S10A6L7EdgeRange949 (by omega) hJ hsub
      ·
        by_cases h : R < 951
        · exact erdos1011PriceN41S10A6L7EdgeRange950 (by omega) hJ hsub
        ·
          by_cases h : R < 952
          · exact erdos1011PriceN41S10A6L7EdgeRange951 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange952 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_60

end ProofLab.Erdos1011N41
