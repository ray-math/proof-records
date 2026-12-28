import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_48
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_49
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_50
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_51
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_52
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_53

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_8 {R J : Nat}
    (hR : 851 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 859
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_48 (by omega) hJ hsub
  ·
    by_cases h : R < 867
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_49 (by omega) hJ hsub
    ·
      by_cases h : R < 876
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_50 (by omega) hJ hsub
      ·
        by_cases h : R < 883
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_51 (by omega) hJ hsub
        ·
          by_cases h : R < 889
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_52 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_53 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_8

end ProofLab.Erdos1011N41
