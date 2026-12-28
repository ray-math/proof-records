import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange909
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange910
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange911
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange913
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange915
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange917

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_55 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 918) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 910
  · exact erdos1011PriceN41S10A6L7EdgeRange909 (by omega) hJ hsub
  ·
    by_cases h : R < 911
    · exact erdos1011PriceN41S10A6L7EdgeRange910 (by omega) hJ hsub
    ·
      by_cases h : R < 913
      · exact erdos1011PriceN41S10A6L7EdgeRange911 (by omega) hJ hsub
      ·
        by_cases h : R < 915
        · exact erdos1011PriceN41S10A6L7EdgeRange913 (by omega) hJ hsub
        ·
          by_cases h : R < 917
          · exact erdos1011PriceN41S10A6L7EdgeRange915 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange917 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_55

end ProofLab.Erdos1011N41
