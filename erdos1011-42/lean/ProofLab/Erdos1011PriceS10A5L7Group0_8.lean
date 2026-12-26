import ProofLab.Erdos1011PriceS10A5L7Range285
import ProofLab.Erdos1011PriceS10A5L7Range291
import ProofLab.Erdos1011PriceS10A5L7Range297
import ProofLab.Erdos1011PriceS10A5L7Range301
import ProofLab.Erdos1011PriceS10A5L7Range305
import ProofLab.Erdos1011PriceS10A5L7Range310

theorem erdos1011PriceS10A5L7Group0_8 {R J : Nat}
    (hR : 285 ≤ R ∧ R < 314) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  by_cases h : R < 291
  · exact erdos1011PriceS10A5L7Range285 (by omega) hJ hsub
  ·
    by_cases h : R < 297
    · exact erdos1011PriceS10A5L7Range291 (by omega) hJ hsub
    ·
      by_cases h : R < 301
      · exact erdos1011PriceS10A5L7Range297 (by omega) hJ hsub
      ·
        by_cases h : R < 305
        · exact erdos1011PriceS10A5L7Range301 (by omega) hJ hsub
        ·
          by_cases h : R < 310
          · exact erdos1011PriceS10A5L7Range305 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A5L7Range310 (by omega) hJ hsub

#print axioms erdos1011PriceS10A5L7Group0_8
