import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_30
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_31
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_32
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_33
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_34
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_35

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_5 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 663
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_30 (by omega) hJ hsub
  ·
    by_cases h : R < 679
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_31 (by omega) hJ hsub
    ·
      by_cases h : R < 689
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_32 (by omega) hJ hsub
      ·
        by_cases h : R < 699
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_33 (by omega) hJ hsub
        ·
          by_cases h : R < 709
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_34 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_35 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_5

end ProofLab.Erdos1011N41
