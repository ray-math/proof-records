import ProofLab.Erdos1011PriceS10A6L7EdgeGroup0_66
import ProofLab.Erdos1011PriceS10A6L7EdgeGroup0_67
import ProofLab.Erdos1011PriceS10A6L7EdgeGroup0_68
import ProofLab.Erdos1011PriceS10A6L7EdgeGroup0_69
import ProofLab.Erdos1011PriceS10A6L7EdgeGroup0_70
import ProofLab.Erdos1011PriceS10A6L7EdgeGroup0_71

theorem erdos1011PriceS10A6L7EdgeGroup1_11 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  by_cases h : R < 995
  · exact erdos1011PriceS10A6L7EdgeGroup0_66 (by omega) hJ hsub
  ·
    by_cases h : R < 1001
    · exact erdos1011PriceS10A6L7EdgeGroup0_67 (by omega) hJ hsub
    ·
      by_cases h : R < 1007
      · exact erdos1011PriceS10A6L7EdgeGroup0_68 (by omega) hJ hsub
      ·
        by_cases h : R < 1013
        · exact erdos1011PriceS10A6L7EdgeGroup0_69 (by omega) hJ hsub
        ·
          by_cases h : R < 1019
          · exact erdos1011PriceS10A6L7EdgeGroup0_70 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L7EdgeGroup0_71 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L7EdgeGroup1_11
