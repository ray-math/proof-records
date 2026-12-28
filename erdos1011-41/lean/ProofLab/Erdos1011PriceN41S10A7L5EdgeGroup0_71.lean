import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange975
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange976
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange978
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange979
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange980
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange981

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_71 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 976
  · exact erdos1011PriceN41S10A7L5EdgeRange975 (by omega) hJ hsub
  ·
    by_cases h : R < 978
    · exact erdos1011PriceN41S10A7L5EdgeRange976 (by omega) hJ hsub
    ·
      by_cases h : R < 979
      · exact erdos1011PriceN41S10A7L5EdgeRange978 (by omega) hJ hsub
      ·
        by_cases h : R < 980
        · exact erdos1011PriceN41S10A7L5EdgeRange979 (by omega) hJ hsub
        ·
          by_cases h : R < 981
          · exact erdos1011PriceN41S10A7L5EdgeRange980 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange981 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_71

end ProofLab.Erdos1011N41
