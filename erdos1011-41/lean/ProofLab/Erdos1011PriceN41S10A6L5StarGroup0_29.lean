import ProofLab.Erdos1011PriceN41S10A6L5StarRange512
import ProofLab.Erdos1011PriceN41S10A6L5StarRange526
import ProofLab.Erdos1011PriceN41S10A6L5StarRange535
import ProofLab.Erdos1011PriceN41S10A6L5StarRange542
import ProofLab.Erdos1011PriceN41S10A6L5StarRange549
import ProofLab.Erdos1011PriceN41S10A6L5StarRange554

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_29 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 558) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 526
  · exact erdos1011PriceN41S10A6L5StarRange512 (by omega) hJ hsub
  ·
    by_cases h : R < 535
    · exact erdos1011PriceN41S10A6L5StarRange526 (by omega) hJ hsub
    ·
      by_cases h : R < 542
      · exact erdos1011PriceN41S10A6L5StarRange535 (by omega) hJ hsub
      ·
        by_cases h : R < 549
        · exact erdos1011PriceN41S10A6L5StarRange542 (by omega) hJ hsub
        ·
          by_cases h : R < 554
          · exact erdos1011PriceN41S10A6L5StarRange549 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange554 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_29

end ProofLab.Erdos1011N41
