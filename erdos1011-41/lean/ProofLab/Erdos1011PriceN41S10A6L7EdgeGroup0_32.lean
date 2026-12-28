import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange679
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange681
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange683
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange685
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange686
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange687

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_32 {R J : Nat}
    (hR : 679 ≤ R ∧ R < 689) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 681
  · exact erdos1011PriceN41S10A6L7EdgeRange679 (by omega) hJ hsub
  ·
    by_cases h : R < 683
    · exact erdos1011PriceN41S10A6L7EdgeRange681 (by omega) hJ hsub
    ·
      by_cases h : R < 685
      · exact erdos1011PriceN41S10A6L7EdgeRange683 (by omega) hJ hsub
      ·
        by_cases h : R < 686
        · exact erdos1011PriceN41S10A6L7EdgeRange685 (by omega) hJ hsub
        ·
          by_cases h : R < 687
          · exact erdos1011PriceN41S10A6L7EdgeRange686 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange687 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_32

end ProofLab.Erdos1011N41
