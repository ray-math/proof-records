import ProofLab.Erdos1011PriceS10A4L9Range984
import ProofLab.Erdos1011PriceS10A4L9Range986
import ProofLab.Erdos1011PriceS10A4L9Range987
import ProofLab.Erdos1011PriceS10A4L9Range988
import ProofLab.Erdos1011PriceS10A4L9Range989
import ProofLab.Erdos1011PriceS10A4L9Range990

theorem erdos1011PriceS10A4L9Group0_55 {R J : Nat}
    (hR : 984 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  by_cases h : R < 986
  · exact erdos1011PriceS10A4L9Range984 (by omega) hJ hsub
  ·
    by_cases h : R < 987
    · exact erdos1011PriceS10A4L9Range986 (by omega) hJ hsub
    ·
      by_cases h : R < 988
      · exact erdos1011PriceS10A4L9Range987 (by omega) hJ hsub
      ·
        by_cases h : R < 989
        · exact erdos1011PriceS10A4L9Range988 (by omega) hJ hsub
        ·
          by_cases h : R < 990
          · exact erdos1011PriceS10A4L9Range989 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L9Range990 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L9Group0_55
