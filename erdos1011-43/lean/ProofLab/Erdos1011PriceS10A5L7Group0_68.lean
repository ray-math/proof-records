import ProofLab.Erdos1011PriceS10A5L7Range1001
import ProofLab.Erdos1011PriceS10A5L7Range1002
import ProofLab.Erdos1011PriceS10A5L7Range1003
import ProofLab.Erdos1011PriceS10A5L7Range1004
import ProofLab.Erdos1011PriceS10A5L7Range1005
import ProofLab.Erdos1011PriceS10A5L7Range1006

theorem erdos1011PriceS10A5L7Group0_68 {R J : Nat}
    (hR : 1001 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  by_cases h : R < 1002
  · exact erdos1011PriceS10A5L7Range1001 (by omega) hJ hsub
  ·
    by_cases h : R < 1003
    · exact erdos1011PriceS10A5L7Range1002 (by omega) hJ hsub
    ·
      by_cases h : R < 1004
      · exact erdos1011PriceS10A5L7Range1003 (by omega) hJ hsub
      ·
        by_cases h : R < 1005
        · exact erdos1011PriceS10A5L7Range1004 (by omega) hJ hsub
        ·
          by_cases h : R < 1006
          · exact erdos1011PriceS10A5L7Range1005 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A5L7Range1006 (by omega) hJ hsub

#print axioms erdos1011PriceS10A5L7Group0_68
