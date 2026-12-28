import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange807
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange809
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange811
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange813
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange814
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange815

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_44 {R J : Nat}
    (hR : 807 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 809
  · exact erdos1011PriceN41S10A6L7EdgeRange807 (by omega) hJ hsub
  ·
    by_cases h : R < 811
    · exact erdos1011PriceN41S10A6L7EdgeRange809 (by omega) hJ hsub
    ·
      by_cases h : R < 813
      · exact erdos1011PriceN41S10A6L7EdgeRange811 (by omega) hJ hsub
      ·
        by_cases h : R < 814
        · exact erdos1011PriceN41S10A6L7EdgeRange813 (by omega) hJ hsub
        ·
          by_cases h : R < 815
          · exact erdos1011PriceN41S10A6L7EdgeRange814 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange815 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_44

end ProofLab.Erdos1011N41
