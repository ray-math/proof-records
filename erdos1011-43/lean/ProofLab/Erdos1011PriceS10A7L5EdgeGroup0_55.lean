import ProofLab.Erdos1011PriceS10A7L5EdgeRange855
import ProofLab.Erdos1011PriceS10A7L5EdgeRange856
import ProofLab.Erdos1011PriceS10A7L5EdgeRange858
import ProofLab.Erdos1011PriceS10A7L5EdgeRange859
import ProofLab.Erdos1011PriceS10A7L5EdgeRange860
import ProofLab.Erdos1011PriceS10A7L5EdgeRange861

theorem erdos1011PriceS10A7L5EdgeGroup0_55 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 856
  · exact erdos1011PriceS10A7L5EdgeRange855 (by omega) hJ hsub
  ·
    by_cases h : R < 858
    · exact erdos1011PriceS10A7L5EdgeRange856 (by omega) hJ hsub
    ·
      by_cases h : R < 859
      · exact erdos1011PriceS10A7L5EdgeRange858 (by omega) hJ hsub
      ·
        by_cases h : R < 860
        · exact erdos1011PriceS10A7L5EdgeRange859 (by omega) hJ hsub
        ·
          by_cases h : R < 861
          · exact erdos1011PriceS10A7L5EdgeRange860 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange861 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_55
