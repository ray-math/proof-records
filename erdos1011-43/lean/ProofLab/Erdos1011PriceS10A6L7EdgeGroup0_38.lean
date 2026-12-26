import ProofLab.Erdos1011PriceS10A6L7EdgeRange739
import ProofLab.Erdos1011PriceS10A6L7EdgeRange741
import ProofLab.Erdos1011PriceS10A6L7EdgeRange743
import ProofLab.Erdos1011PriceS10A6L7EdgeRange745
import ProofLab.Erdos1011PriceS10A6L7EdgeRange746
import ProofLab.Erdos1011PriceS10A6L7EdgeRange747

theorem erdos1011PriceS10A6L7EdgeGroup0_38 {R J : Nat}
    (hR : 739 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  by_cases h : R < 741
  · exact erdos1011PriceS10A6L7EdgeRange739 (by omega) hJ hsub
  ·
    by_cases h : R < 743
    · exact erdos1011PriceS10A6L7EdgeRange741 (by omega) hJ hsub
    ·
      by_cases h : R < 745
      · exact erdos1011PriceS10A6L7EdgeRange743 (by omega) hJ hsub
      ·
        by_cases h : R < 746
        · exact erdos1011PriceS10A6L7EdgeRange745 (by omega) hJ hsub
        ·
          by_cases h : R < 747
          · exact erdos1011PriceS10A6L7EdgeRange746 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L7EdgeRange747 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L7EdgeGroup0_38
