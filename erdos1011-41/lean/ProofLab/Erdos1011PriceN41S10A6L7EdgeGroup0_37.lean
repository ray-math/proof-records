import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange731
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange732
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange733
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange734
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange735
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange736

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_37 {R J : Nat}
    (hR : 731 ≤ R ∧ R < 739) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 732
  · exact erdos1011PriceN41S10A6L7EdgeRange731 (by omega) hJ hsub
  ·
    by_cases h : R < 733
    · exact erdos1011PriceN41S10A6L7EdgeRange732 (by omega) hJ hsub
    ·
      by_cases h : R < 734
      · exact erdos1011PriceN41S10A6L7EdgeRange733 (by omega) hJ hsub
      ·
        by_cases h : R < 735
        · exact erdos1011PriceN41S10A6L7EdgeRange734 (by omega) hJ hsub
        ·
          by_cases h : R < 736
          · exact erdos1011PriceN41S10A6L7EdgeRange735 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange736 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_37

end ProofLab.Erdos1011N41
