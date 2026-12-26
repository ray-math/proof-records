import ProofLab.Erdos1011PriceS10A4L9Range0
import ProofLab.Erdos1011PriceS10A4L9Range16
import ProofLab.Erdos1011PriceS10A4L9Range31
import ProofLab.Erdos1011PriceS10A4L9Range44
import ProofLab.Erdos1011PriceS10A4L9Range54
import ProofLab.Erdos1011PriceS10A4L9Range62

theorem erdos1011PriceS10A4L9Group0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 74) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  by_cases h : R < 16
  · exact erdos1011PriceS10A4L9Range0 (by omega) hJ hsub
  ·
    by_cases h : R < 31
    · exact erdos1011PriceS10A4L9Range16 (by omega) hJ hsub
    ·
      by_cases h : R < 44
      · exact erdos1011PriceS10A4L9Range31 (by omega) hJ hsub
      ·
        by_cases h : R < 54
        · exact erdos1011PriceS10A4L9Range44 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceS10A4L9Range54 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L9Range62 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L9Group0_0
