import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_18
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_19
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_20
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_21
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_22
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_23

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_3 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 470
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_18 (by omega) hJ hsub
  ·
    by_cases h : R < 477
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_19 (by omega) hJ hsub
    ·
      by_cases h : R < 487
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_20 (by omega) hJ hsub
      ·
        by_cases h : R < 494
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_21 (by omega) hJ hsub
        ·
          by_cases h : R < 501
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_22 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_23 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_3

end ProofLab.Erdos1011N41
