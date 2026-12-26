import ProofLab.Erdos1011PriceS10A7L5EdgeRange741
import ProofLab.Erdos1011PriceS10A7L5EdgeRange742
import ProofLab.Erdos1011PriceS10A7L5EdgeRange743
import ProofLab.Erdos1011PriceS10A7L5EdgeRange744
import ProofLab.Erdos1011PriceS10A7L5EdgeRange745
import ProofLab.Erdos1011PriceS10A7L5EdgeRange746

theorem erdos1011PriceS10A7L5EdgeGroup0_44 {R J : Nat}
    (hR : 741 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 742
  · exact erdos1011PriceS10A7L5EdgeRange741 (by omega) hJ hsub
  ·
    by_cases h : R < 743
    · exact erdos1011PriceS10A7L5EdgeRange742 (by omega) hJ hsub
    ·
      by_cases h : R < 744
      · exact erdos1011PriceS10A7L5EdgeRange743 (by omega) hJ hsub
      ·
        by_cases h : R < 745
        · exact erdos1011PriceS10A7L5EdgeRange744 (by omega) hJ hsub
        ·
          by_cases h : R < 746
          · exact erdos1011PriceS10A7L5EdgeRange745 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange746 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_44
