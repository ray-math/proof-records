import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange587
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange591
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange596
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange599
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange602
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange605

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_27 {R J : Nat}
    (hR : 587 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 591
  · exact erdos1011PriceN41S10A6L7EdgeRange587 (by omega) hJ hsub
  ·
    by_cases h : R < 596
    · exact erdos1011PriceN41S10A6L7EdgeRange591 (by omega) hJ hsub
    ·
      by_cases h : R < 599
      · exact erdos1011PriceN41S10A6L7EdgeRange596 (by omega) hJ hsub
      ·
        by_cases h : R < 602
        · exact erdos1011PriceN41S10A6L7EdgeRange599 (by omega) hJ hsub
        ·
          by_cases h : R < 605
          · exact erdos1011PriceN41S10A6L7EdgeRange602 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange605 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_27

end ProofLab.Erdos1011N41
