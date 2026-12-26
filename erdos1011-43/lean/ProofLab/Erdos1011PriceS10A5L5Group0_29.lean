import ProofLab.Erdos1011PriceS10A5L5Range512
import ProofLab.Erdos1011PriceS10A5L5Range526
import ProofLab.Erdos1011PriceS10A5L5Range535
import ProofLab.Erdos1011PriceS10A5L5Range542
import ProofLab.Erdos1011PriceS10A5L5Range549
import ProofLab.Erdos1011PriceS10A5L5Range554

theorem erdos1011PriceS10A5L5Group0_29 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 558) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  by_cases h : R < 526
  · exact erdos1011PriceS10A5L5Range512 (by omega) hJ hsub
  ·
    by_cases h : R < 535
    · exact erdos1011PriceS10A5L5Range526 (by omega) hJ hsub
    ·
      by_cases h : R < 542
      · exact erdos1011PriceS10A5L5Range535 (by omega) hJ hsub
      ·
        by_cases h : R < 549
        · exact erdos1011PriceS10A5L5Range542 (by omega) hJ hsub
        ·
          by_cases h : R < 554
          · exact erdos1011PriceS10A5L5Range549 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A5L5Range554 (by omega) hJ hsub

#print axioms erdos1011PriceS10A5L5Group0_29
