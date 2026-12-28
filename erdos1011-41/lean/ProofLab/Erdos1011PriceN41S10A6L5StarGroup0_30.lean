import ProofLab.Erdos1011PriceN41S10A6L5StarRange558
import ProofLab.Erdos1011PriceN41S10A6L5StarRange562
import ProofLab.Erdos1011PriceN41S10A6L5StarRange566
import ProofLab.Erdos1011PriceN41S10A6L5StarRange569
import ProofLab.Erdos1011PriceN41S10A6L5StarRange572
import ProofLab.Erdos1011PriceN41S10A6L5StarRange574

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_30 {R J : Nat}
    (hR : 558 ≤ R ∧ R < 577) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 562
  · exact erdos1011PriceN41S10A6L5StarRange558 (by omega) hJ hsub
  ·
    by_cases h : R < 566
    · exact erdos1011PriceN41S10A6L5StarRange562 (by omega) hJ hsub
    ·
      by_cases h : R < 569
      · exact erdos1011PriceN41S10A6L5StarRange566 (by omega) hJ hsub
      ·
        by_cases h : R < 572
        · exact erdos1011PriceN41S10A6L5StarRange569 (by omega) hJ hsub
        ·
          by_cases h : R < 574
          · exact erdos1011PriceN41S10A6L5StarRange572 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange574 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_30

end ProofLab.Erdos1011N41
