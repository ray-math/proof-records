import ProofLab.Erdos1011PriceS10A5L5Range862
import ProofLab.Erdos1011PriceS10A5L5Range863
import ProofLab.Erdos1011PriceS10A5L5Range864
import ProofLab.Erdos1011PriceS10A5L5Range867
import ProofLab.Erdos1011PriceS10A5L5Range869
import ProofLab.Erdos1011PriceS10A5L5Range870

theorem erdos1011PriceS10A5L5Group0_56 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 871) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  by_cases h : R < 863
  · exact erdos1011PriceS10A5L5Range862 (by omega) hJ hsub
  ·
    by_cases h : R < 864
    · exact erdos1011PriceS10A5L5Range863 (by omega) hJ hsub
    ·
      by_cases h : R < 867
      · exact erdos1011PriceS10A5L5Range864 (by omega) hJ hsub
      ·
        by_cases h : R < 869
        · exact erdos1011PriceS10A5L5Range867 (by omega) hJ hsub
        ·
          by_cases h : R < 870
          · exact erdos1011PriceS10A5L5Range869 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A5L5Range870 (by omega) hJ hsub

#print axioms erdos1011PriceS10A5L5Group0_56
