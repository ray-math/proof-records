import ProofLab.Erdos1011PriceS10A4L7Range743
import ProofLab.Erdos1011PriceS10A4L7Range745
import ProofLab.Erdos1011PriceS10A4L7Range746
import ProofLab.Erdos1011PriceS10A4L7Range747
import ProofLab.Erdos1011PriceS10A4L7Range748
import ProofLab.Erdos1011PriceS10A4L7Range749

theorem erdos1011PriceS10A4L7Group0_38 {R J : Nat}
    (hR : 743 ≤ R ∧ R < 750) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  by_cases h : R < 745
  · exact erdos1011PriceS10A4L7Range743 (by omega) hJ hsub
  ·
    by_cases h : R < 746
    · exact erdos1011PriceS10A4L7Range745 (by omega) hJ hsub
    ·
      by_cases h : R < 747
      · exact erdos1011PriceS10A4L7Range746 (by omega) hJ hsub
      ·
        by_cases h : R < 748
        · exact erdos1011PriceS10A4L7Range747 (by omega) hJ hsub
        ·
          by_cases h : R < 749
          · exact erdos1011PriceS10A4L7Range748 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L7Range749 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L7Group0_38
