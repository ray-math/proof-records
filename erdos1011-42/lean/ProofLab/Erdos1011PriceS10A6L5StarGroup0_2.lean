import ProofLab.Erdos1011PriceS10A6L5StarRange113
import ProofLab.Erdos1011PriceS10A6L5StarRange117
import ProofLab.Erdos1011PriceS10A6L5StarRange120
import ProofLab.Erdos1011PriceS10A6L5StarRange123
import ProofLab.Erdos1011PriceS10A6L5StarRange125
import ProofLab.Erdos1011PriceS10A6L5StarRange127

theorem erdos1011PriceS10A6L5StarGroup0_2 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  by_cases h : R < 117
  · exact erdos1011PriceS10A6L5StarRange113 (by omega) hJ hsub
  ·
    by_cases h : R < 120
    · exact erdos1011PriceS10A6L5StarRange117 (by omega) hJ hsub
    ·
      by_cases h : R < 123
      · exact erdos1011PriceS10A6L5StarRange120 (by omega) hJ hsub
      ·
        by_cases h : R < 125
        · exact erdos1011PriceS10A6L5StarRange123 (by omega) hJ hsub
        ·
          by_cases h : R < 127
          · exact erdos1011PriceS10A6L5StarRange125 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L5StarRange127 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L5StarGroup0_2
