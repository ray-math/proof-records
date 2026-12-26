import ProofLab.Erdos1011PriceS10A4L5Range235
import ProofLab.Erdos1011PriceS10A4L5Range237
import ProofLab.Erdos1011PriceS10A4L5Range238
import ProofLab.Erdos1011PriceS10A4L5Range239
import ProofLab.Erdos1011PriceS10A4L5Range241
import ProofLab.Erdos1011PriceS10A4L5Range243

theorem erdos1011PriceS10A4L5Group0_7 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  by_cases h : R < 237
  · exact erdos1011PriceS10A4L5Range235 (by omega) hJ hsub
  ·
    by_cases h : R < 238
    · exact erdos1011PriceS10A4L5Range237 (by omega) hJ hsub
    ·
      by_cases h : R < 239
      · exact erdos1011PriceS10A4L5Range238 (by omega) hJ hsub
      ·
        by_cases h : R < 241
        · exact erdos1011PriceS10A4L5Range239 (by omega) hJ hsub
        ·
          by_cases h : R < 243
          · exact erdos1011PriceS10A4L5Range241 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A4L5Range243 (by omega) hJ hsub

#print axioms erdos1011PriceS10A4L5Group0_7
