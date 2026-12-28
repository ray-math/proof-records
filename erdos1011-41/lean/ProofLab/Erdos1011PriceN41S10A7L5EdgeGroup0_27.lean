import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange500
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange501
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange502
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange503
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange504
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange505

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_27 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 506) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 501
  · exact erdos1011PriceN41S10A7L5EdgeRange500 (by omega) hJ hsub
  ·
    by_cases h : R < 502
    · exact erdos1011PriceN41S10A7L5EdgeRange501 (by omega) hJ hsub
    ·
      by_cases h : R < 503
      · exact erdos1011PriceN41S10A7L5EdgeRange502 (by omega) hJ hsub
      ·
        by_cases h : R < 504
        · exact erdos1011PriceN41S10A7L5EdgeRange503 (by omega) hJ hsub
        ·
          by_cases h : R < 505
          · exact erdos1011PriceN41S10A7L5EdgeRange504 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange505 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_27

end ProofLab.Erdos1011N41
