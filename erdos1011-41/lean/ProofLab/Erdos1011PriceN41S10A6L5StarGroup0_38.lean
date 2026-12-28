import ProofLab.Erdos1011PriceN41S10A6L5StarRange686
import ProofLab.Erdos1011PriceN41S10A6L5StarRange687
import ProofLab.Erdos1011PriceN41S10A6L5StarRange689
import ProofLab.Erdos1011PriceN41S10A6L5StarRange691
import ProofLab.Erdos1011PriceN41S10A6L5StarRange693
import ProofLab.Erdos1011PriceN41S10A6L5StarRange694

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_38 {R J : Nat}
    (hR : 686 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 687
  · exact erdos1011PriceN41S10A6L5StarRange686 (by omega) hJ hsub
  ·
    by_cases h : R < 689
    · exact erdos1011PriceN41S10A6L5StarRange687 (by omega) hJ hsub
    ·
      by_cases h : R < 691
      · exact erdos1011PriceN41S10A6L5StarRange689 (by omega) hJ hsub
      ·
        by_cases h : R < 693
        · exact erdos1011PriceN41S10A6L5StarRange691 (by omega) hJ hsub
        ·
          by_cases h : R < 694
          · exact erdos1011PriceN41S10A6L5StarRange693 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange694 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_38

end ProofLab.Erdos1011N41
