import ProofLab.Erdos1011PriceN41S10A4L9Group0_36
import ProofLab.Erdos1011PriceN41S10A4L9Group0_37
import ProofLab.Erdos1011PriceN41S10A4L9Group0_38
import ProofLab.Erdos1011PriceN41S10A4L9Group0_39
import ProofLab.Erdos1011PriceN41S10A4L9Group0_40
import ProofLab.Erdos1011PriceN41S10A4L9Group0_41

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group1_6 {R J : Nat}
    (hR : 787 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 807
  · exact erdos1011PriceN41S10A4L9Group0_36 (by omega) hJ hsub
  ·
    by_cases h : R < 821
    · exact erdos1011PriceN41S10A4L9Group0_37 (by omega) hJ hsub
    ·
      by_cases h : R < 831
      · exact erdos1011PriceN41S10A4L9Group0_38 (by omega) hJ hsub
      ·
        by_cases h : R < 847
        · exact erdos1011PriceN41S10A4L9Group0_39 (by omega) hJ hsub
        ·
          by_cases h : R < 856
          · exact erdos1011PriceN41S10A4L9Group0_40 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Group0_41 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group1_6

end ProofLab.Erdos1011N41
