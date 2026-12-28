import ProofLab.Erdos1011PriceN41S10A4L5Range702
import ProofLab.Erdos1011PriceN41S10A4L5Range703
import ProofLab.Erdos1011PriceN41S10A4L5Range704
import ProofLab.Erdos1011PriceN41S10A4L5Range709
import ProofLab.Erdos1011PriceN41S10A4L5Range711
import ProofLab.Erdos1011PriceN41S10A4L5Range713

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_40 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 703
  · exact erdos1011PriceN41S10A4L5Range702 (by omega) hJ hsub
  ·
    by_cases h : R < 704
    · exact erdos1011PriceN41S10A4L5Range703 (by omega) hJ hsub
    ·
      by_cases h : R < 709
      · exact erdos1011PriceN41S10A4L5Range704 (by omega) hJ hsub
      ·
        by_cases h : R < 711
        · exact erdos1011PriceN41S10A4L5Range709 (by omega) hJ hsub
        ·
          by_cases h : R < 713
          · exact erdos1011PriceN41S10A4L5Range711 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range713 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_40

end ProofLab.Erdos1011N41
