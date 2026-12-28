import ProofLab.Erdos1011PriceN41S10A6L5StarRange603
import ProofLab.Erdos1011PriceN41S10A6L5StarRange605
import ProofLab.Erdos1011PriceN41S10A6L5StarRange607
import ProofLab.Erdos1011PriceN41S10A6L5StarRange611
import ProofLab.Erdos1011PriceN41S10A6L5StarRange614
import ProofLab.Erdos1011PriceN41S10A6L5StarRange617

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_32 {R J : Nat}
    (hR : 603 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 605
  · exact erdos1011PriceN41S10A6L5StarRange603 (by omega) hJ hsub
  ·
    by_cases h : R < 607
    · exact erdos1011PriceN41S10A6L5StarRange605 (by omega) hJ hsub
    ·
      by_cases h : R < 611
      · exact erdos1011PriceN41S10A6L5StarRange607 (by omega) hJ hsub
      ·
        by_cases h : R < 614
        · exact erdos1011PriceN41S10A6L5StarRange611 (by omega) hJ hsub
        ·
          by_cases h : R < 617
          · exact erdos1011PriceN41S10A6L5StarRange614 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange617 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_32

end ProofLab.Erdos1011N41
