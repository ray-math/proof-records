import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange732
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange733
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange734
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange735
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange736
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange739

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_43 {R J : Nat}
    (hR : 732 ≤ R ∧ R < 741) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 733
  · exact erdos1011PriceN41S10A7L5EdgeRange732 (by omega) hJ hsub
  ·
    by_cases h : R < 734
    · exact erdos1011PriceN41S10A7L5EdgeRange733 (by omega) hJ hsub
    ·
      by_cases h : R < 735
      · exact erdos1011PriceN41S10A7L5EdgeRange734 (by omega) hJ hsub
      ·
        by_cases h : R < 736
        · exact erdos1011PriceN41S10A7L5EdgeRange735 (by omega) hJ hsub
        ·
          by_cases h : R < 739
          · exact erdos1011PriceN41S10A7L5EdgeRange736 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange739 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_43

end ProofLab.Erdos1011N41
