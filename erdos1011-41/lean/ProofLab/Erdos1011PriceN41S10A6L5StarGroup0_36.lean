import ProofLab.Erdos1011PriceN41S10A6L5StarRange653
import ProofLab.Erdos1011PriceN41S10A6L5StarRange657
import ProofLab.Erdos1011PriceN41S10A6L5StarRange661
import ProofLab.Erdos1011PriceN41S10A6L5StarRange664
import ProofLab.Erdos1011PriceN41S10A6L5StarRange667
import ProofLab.Erdos1011PriceN41S10A6L5StarRange669

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_36 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 671) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 657
  · exact erdos1011PriceN41S10A6L5StarRange653 (by omega) hJ hsub
  ·
    by_cases h : R < 661
    · exact erdos1011PriceN41S10A6L5StarRange657 (by omega) hJ hsub
    ·
      by_cases h : R < 664
      · exact erdos1011PriceN41S10A6L5StarRange661 (by omega) hJ hsub
      ·
        by_cases h : R < 667
        · exact erdos1011PriceN41S10A6L5StarRange664 (by omega) hJ hsub
        ·
          by_cases h : R < 669
          · exact erdos1011PriceN41S10A6L5StarRange667 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange669 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_36

end ProofLab.Erdos1011N41
