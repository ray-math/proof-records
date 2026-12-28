import ProofLab.Erdos1011PriceN41S10A6L5StarRange619
import ProofLab.Erdos1011PriceN41S10A6L5StarRange621
import ProofLab.Erdos1011PriceN41S10A6L5StarRange622
import ProofLab.Erdos1011PriceN41S10A6L5StarRange623
import ProofLab.Erdos1011PriceN41S10A6L5StarRange625
import ProofLab.Erdos1011PriceN41S10A6L5StarRange627

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_33 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 621
  · exact erdos1011PriceN41S10A6L5StarRange619 (by omega) hJ hsub
  ·
    by_cases h : R < 622
    · exact erdos1011PriceN41S10A6L5StarRange621 (by omega) hJ hsub
    ·
      by_cases h : R < 623
      · exact erdos1011PriceN41S10A6L5StarRange622 (by omega) hJ hsub
      ·
        by_cases h : R < 625
        · exact erdos1011PriceN41S10A6L5StarRange623 (by omega) hJ hsub
        ·
          by_cases h : R < 627
          · exact erdos1011PriceN41S10A6L5StarRange625 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange627 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_33

end ProofLab.Erdos1011N41
