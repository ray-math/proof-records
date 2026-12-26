import ProofLab.Erdos1011PriceS10A4L5Range732
import ProofLab.Erdos1011PriceS10A4L5Range733
import ProofLab.Erdos1011PriceS10A4L5Range734
import ProofLab.Erdos1011PriceS10A4L5Range735
import ProofLab.Erdos1011PriceS10A4L5Range736
import ProofLab.Erdos1011PriceS10A4L5Range739

theorem erdos1011PriceS10A4L5Group0_43 {R J : Nat}
    (hR : 732 ≤ R ∧ R < 741) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  by_cases h : R < 733
  · exact erdos1011PriceS10A4L5Range732 (by omega) hJ hsub
  ·
    by_cases h : R < 734
    · exact erdos1011PriceS10A4L5Range733 (by omega) hJ hsub
    ·
      by_cases h : R < 735
      · exact erdos1011PriceS10A4L5Range734 (by omega) hJ hsub
      ·
        by_cases h : R < 736
        · exact erdos1011PriceS10A4L5Range735 (by omega) hJ hsub
        ·
          by_cases h : R < 739
          · exact erdos1011PriceS10A4L5Range736 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L5Range739 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L5Group0_43
