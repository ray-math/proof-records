import ProofLab.Erdos1011PriceS10A6L5StarGroup2_0
import ProofLab.Erdos1011PriceS10A6L5StarGroup2_1
import ProofLab.Erdos1011PriceS10A6L5StarGroup2_2

theorem erdos1011PriceS10A6L5StarGroup3_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  by_cases h : R < 653
  · exact erdos1011PriceS10A6L5StarGroup2_0 (by omega) hJ hsub
  ·
    by_cases h : R < 982
    · exact erdos1011PriceS10A6L5StarGroup2_1 (by omega) hJ hsub
    ·
      exact erdos1011PriceS10A6L5StarGroup2_2 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L5StarGroup3_0
