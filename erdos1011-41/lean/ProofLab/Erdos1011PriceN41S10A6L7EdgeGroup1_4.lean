import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_24
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_25
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_26
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_27
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_28
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_29

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_4 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 639) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 526
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_24 (by omega) hJ hsub
  ·
    by_cases h : R < 561
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_25 (by omega) hJ hsub
    ·
      by_cases h : R < 587
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_26 (by omega) hJ hsub
      ·
        by_cases h : R < 607
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_27 (by omega) hJ hsub
        ·
          by_cases h : R < 629
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_28 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_29 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_4

end ProofLab.Erdos1011N41
