import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange501
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange502
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange503
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange504
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange505
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange506

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_23 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 502
  · exact erdos1011PriceN41S10A6L7EdgeRange501 (by omega) hJ hsub
  ·
    by_cases h : R < 503
    · exact erdos1011PriceN41S10A6L7EdgeRange502 (by omega) hJ hsub
    ·
      by_cases h : R < 504
      · exact erdos1011PriceN41S10A6L7EdgeRange503 (by omega) hJ hsub
      ·
        by_cases h : R < 505
        · exact erdos1011PriceN41S10A6L7EdgeRange504 (by omega) hJ hsub
        ·
          by_cases h : R < 506
          · exact erdos1011PriceN41S10A6L7EdgeRange505 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange506 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_23

end ProofLab.Erdos1011N41
