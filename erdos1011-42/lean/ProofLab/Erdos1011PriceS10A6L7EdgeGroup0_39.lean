import ProofLab.Erdos1011PriceS10A6L7EdgeRange748
import ProofLab.Erdos1011PriceS10A6L7EdgeRange749
import ProofLab.Erdos1011PriceS10A6L7EdgeRange750
import ProofLab.Erdos1011PriceS10A6L7EdgeRange751
import ProofLab.Erdos1011PriceS10A6L7EdgeRange752
import ProofLab.Erdos1011PriceS10A6L7EdgeRange754

theorem erdos1011PriceS10A6L7EdgeGroup0_39 {R J : Nat}
    (hR : 748 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  by_cases h : R < 749
  · exact erdos1011PriceS10A6L7EdgeRange748 (by omega) hJ hsub
  ·
    by_cases h : R < 750
    · exact erdos1011PriceS10A6L7EdgeRange749 (by omega) hJ hsub
    ·
      by_cases h : R < 751
      · exact erdos1011PriceS10A6L7EdgeRange750 (by omega) hJ hsub
      ·
        by_cases h : R < 752
        · exact erdos1011PriceS10A6L7EdgeRange751 (by omega) hJ hsub
        ·
          by_cases h : R < 754
          · exact erdos1011PriceS10A6L7EdgeRange752 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L7EdgeRange754 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L7EdgeGroup0_39
