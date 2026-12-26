import ProofLab.Erdos1011PriceS10A4L5Range629
import ProofLab.Erdos1011PriceS10A4L5Range630
import ProofLab.Erdos1011PriceS10A4L5Range631
import ProofLab.Erdos1011PriceS10A4L5Range632
import ProofLab.Erdos1011PriceS10A4L5Range634
import ProofLab.Erdos1011PriceS10A4L5Range635

theorem erdos1011PriceS10A4L5Group0_34 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 636) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  by_cases h : R < 630
  · exact erdos1011PriceS10A4L5Range629 (by omega) hJ hsub
  ·
    by_cases h : R < 631
    · exact erdos1011PriceS10A4L5Range630 (by omega) hJ hsub
    ·
      by_cases h : R < 632
      · exact erdos1011PriceS10A4L5Range631 (by omega) hJ hsub
      ·
        by_cases h : R < 634
        · exact erdos1011PriceS10A4L5Range632 (by omega) hJ hsub
        ·
          by_cases h : R < 635
          · exact erdos1011PriceS10A4L5Range634 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L5Range635 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L5Group0_34
