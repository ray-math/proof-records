import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange910
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange911
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange913
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange915
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange917
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange918

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_62 {R J : Nat}
    (hR : 910 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 911
  · exact erdos1011PriceN41S10A7L5EdgeRange910 (by omega) hJ hsub
  ·
    by_cases h : R < 913
    · exact erdos1011PriceN41S10A7L5EdgeRange911 (by omega) hJ hsub
    ·
      by_cases h : R < 915
      · exact erdos1011PriceN41S10A7L5EdgeRange913 (by omega) hJ hsub
      ·
        by_cases h : R < 917
        · exact erdos1011PriceN41S10A7L5EdgeRange915 (by omega) hJ hsub
        ·
          by_cases h : R < 918
          · exact erdos1011PriceN41S10A7L5EdgeRange917 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange918 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_62

end ProofLab.Erdos1011N41
