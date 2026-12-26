import ProofLab.Erdos1011PriceS10A4L5Range220
import ProofLab.Erdos1011PriceS10A4L5Range222
import ProofLab.Erdos1011PriceS10A4L5Range224
import ProofLab.Erdos1011PriceS10A4L5Range229
import ProofLab.Erdos1011PriceS10A4L5Range231
import ProofLab.Erdos1011PriceS10A4L5Range233

theorem erdos1011PriceS10A4L5Group0_6 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  by_cases h : R < 222
  · exact erdos1011PriceS10A4L5Range220 (by omega) hJ hsub
  ·
    by_cases h : R < 224
    · exact erdos1011PriceS10A4L5Range222 (by omega) hJ hsub
    ·
      by_cases h : R < 229
      · exact erdos1011PriceS10A4L5Range224 (by omega) hJ hsub
      ·
        by_cases h : R < 231
        · exact erdos1011PriceS10A4L5Range229 (by omega) hJ hsub
        ·
          by_cases h : R < 233
          · exact erdos1011PriceS10A4L5Range231 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L5Range233 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L5Group0_6
