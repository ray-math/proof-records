import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange709
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange712
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange715
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange717
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange719
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange721

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_35 {R J : Nat}
    (hR : 709 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 712
  · exact erdos1011PriceN41S10A6L7EdgeRange709 (by omega) hJ hsub
  ·
    by_cases h : R < 715
    · exact erdos1011PriceN41S10A6L7EdgeRange712 (by omega) hJ hsub
    ·
      by_cases h : R < 717
      · exact erdos1011PriceN41S10A6L7EdgeRange715 (by omega) hJ hsub
      ·
        by_cases h : R < 719
        · exact erdos1011PriceN41S10A6L7EdgeRange717 (by omega) hJ hsub
        ·
          by_cases h : R < 721
          · exact erdos1011PriceN41S10A6L7EdgeRange719 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange721 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_35

end ProofLab.Erdos1011N41
