import ProofLab.Erdos1011PriceS10A4L5Range1000
import ProofLab.Erdos1011PriceS10A4L5Range1001
import ProofLab.Erdos1011PriceS10A4L5Range1002
import ProofLab.Erdos1011PriceS10A4L5Range1003
import ProofLab.Erdos1011PriceS10A4L5Range1004
import ProofLab.Erdos1011PriceS10A4L5Range1005

theorem erdos1011PriceS10A4L5Group0_75 {R J : Nat}
    (hR : 1000 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  by_cases h : R < 1001
  · exact erdos1011PriceS10A4L5Range1000 (by omega) hJ hsub
  ·
    by_cases h : R < 1002
    · exact erdos1011PriceS10A4L5Range1001 (by omega) hJ hsub
    ·
      by_cases h : R < 1003
      · exact erdos1011PriceS10A4L5Range1002 (by omega) hJ hsub
      ·
        by_cases h : R < 1004
        · exact erdos1011PriceS10A4L5Range1003 (by omega) hJ hsub
        ·
          by_cases h : R < 1005
          · exact erdos1011PriceS10A4L5Range1004 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L5Range1005 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L5Group0_75
