import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_36
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_37
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_38
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_39
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_40
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_41

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_6 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 731
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_36 (by omega) hJ hsub
  ·
    by_cases h : R < 739
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_37 (by omega) hJ hsub
    ·
      by_cases h : R < 748
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_38 (by omega) hJ hsub
      ·
        by_cases h : R < 755
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_39 (by omega) hJ hsub
        ·
          by_cases h : R < 761
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_40 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_41 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_6

end ProofLab.Erdos1011N41
