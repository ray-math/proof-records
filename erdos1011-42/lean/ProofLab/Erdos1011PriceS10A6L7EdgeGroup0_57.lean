import ProofLab.Erdos1011PriceS10A6L7EdgeRange925
import ProofLab.Erdos1011PriceS10A6L7EdgeRange926
import ProofLab.Erdos1011PriceS10A6L7EdgeRange927
import ProofLab.Erdos1011PriceS10A6L7EdgeRange928
import ProofLab.Erdos1011PriceS10A6L7EdgeRange931
import ProofLab.Erdos1011PriceS10A6L7EdgeRange933

theorem erdos1011PriceS10A6L7EdgeGroup0_57 {R J : Nat}
    (hR : 925 ≤ R ∧ R < 934) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  by_cases h : R < 926
  · exact erdos1011PriceS10A6L7EdgeRange925 (by omega) hJ hsub
  ·
    by_cases h : R < 927
    · exact erdos1011PriceS10A6L7EdgeRange926 (by omega) hJ hsub
    ·
      by_cases h : R < 928
      · exact erdos1011PriceS10A6L7EdgeRange927 (by omega) hJ hsub
      ·
        by_cases h : R < 931
        · exact erdos1011PriceS10A6L7EdgeRange928 (by omega) hJ hsub
        ·
          by_cases h : R < 933
          · exact erdos1011PriceS10A6L7EdgeRange931 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L7EdgeRange933 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L7EdgeGroup0_57
