import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange0
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange16
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange31
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange44
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange54
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange62

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 75) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 16
  · exact erdos1011PriceN41S10A6L7EdgeRange0 (by omega) hJ hsub
  ·
    by_cases h : R < 31
    · exact erdos1011PriceN41S10A6L7EdgeRange16 (by omega) hJ hsub
    ·
      by_cases h : R < 44
      · exact erdos1011PriceN41S10A6L7EdgeRange31 (by omega) hJ hsub
      ·
        by_cases h : R < 54
        · exact erdos1011PriceN41S10A6L7EdgeRange44 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceN41S10A6L7EdgeRange54 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange62 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_0

end ProofLab.Erdos1011N41
