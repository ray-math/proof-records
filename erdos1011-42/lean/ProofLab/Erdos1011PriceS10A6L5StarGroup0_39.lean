import ProofLab.Erdos1011PriceS10A6L5StarRange695
import ProofLab.Erdos1011PriceS10A6L5StarRange696
import ProofLab.Erdos1011PriceS10A6L5StarRange698
import ProofLab.Erdos1011PriceS10A6L5StarRange699
import ProofLab.Erdos1011PriceS10A6L5StarRange700
import ProofLab.Erdos1011PriceS10A6L5StarRange701

theorem erdos1011PriceS10A6L5StarGroup0_39 {R J : Nat}
    (hR : 695 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  by_cases h : R < 696
  · exact erdos1011PriceS10A6L5StarRange695 (by omega) hJ hsub
  ·
    by_cases h : R < 698
    · exact erdos1011PriceS10A6L5StarRange696 (by omega) hJ hsub
    ·
      by_cases h : R < 699
      · exact erdos1011PriceS10A6L5StarRange698 (by omega) hJ hsub
      ·
        by_cases h : R < 700
        · exact erdos1011PriceS10A6L5StarRange699 (by omega) hJ hsub
        ·
          by_cases h : R < 701
          · exact erdos1011PriceS10A6L5StarRange700 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L5StarRange701 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L5StarGroup0_39
