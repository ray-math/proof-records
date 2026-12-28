import ProofLab.Erdos1011PriceN41S10A6L5StarRange671
import ProofLab.Erdos1011PriceN41S10A6L5StarRange675
import ProofLab.Erdos1011PriceN41S10A6L5StarRange678
import ProofLab.Erdos1011PriceN41S10A6L5StarRange681
import ProofLab.Erdos1011PriceN41S10A6L5StarRange683
import ProofLab.Erdos1011PriceN41S10A6L5StarRange685

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_37 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 675
  · exact erdos1011PriceN41S10A6L5StarRange671 (by omega) hJ hsub
  ·
    by_cases h : R < 678
    · exact erdos1011PriceN41S10A6L5StarRange675 (by omega) hJ hsub
    ·
      by_cases h : R < 681
      · exact erdos1011PriceN41S10A6L5StarRange678 (by omega) hJ hsub
      ·
        by_cases h : R < 683
        · exact erdos1011PriceN41S10A6L5StarRange681 (by omega) hJ hsub
        ·
          by_cases h : R < 685
          · exact erdos1011PriceN41S10A6L5StarRange683 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange685 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_37

end ProofLab.Erdos1011N41
