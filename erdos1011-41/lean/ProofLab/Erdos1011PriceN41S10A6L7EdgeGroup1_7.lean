import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_42
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_43
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_44
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_45
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_46
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_47

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_7 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 791
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_42 (by omega) hJ hsub
  ·
    by_cases h : R < 807
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_43 (by omega) hJ hsub
    ·
      by_cases h : R < 817
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_44 (by omega) hJ hsub
      ·
        by_cases h : R < 827
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_45 (by omega) hJ hsub
        ·
          by_cases h : R < 837
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_46 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_47 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_7

end ProofLab.Erdos1011N41
