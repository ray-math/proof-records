import ProofLab.Erdos1011PriceN41S10A5L5Range1018
import ProofLab.Erdos1011PriceN41S10A5L5Range1019
import ProofLab.Erdos1011PriceN41S10A5L5Range1020
import ProofLab.Erdos1011PriceN41S10A5L5Range1021
import ProofLab.Erdos1011PriceN41S10A5L5Range1022
import ProofLab.Erdos1011PriceN41S10A5L5Range1023

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_78 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 1019
  · exact erdos1011PriceN41S10A5L5Range1018 (by omega) hJ hsub
  ·
    by_cases h : R < 1020
    · exact erdos1011PriceN41S10A5L5Range1019 (by omega) hJ hsub
    ·
      by_cases h : R < 1021
      · exact erdos1011PriceN41S10A5L5Range1020 (by omega) hJ hsub
      ·
        by_cases h : R < 1022
        · exact erdos1011PriceN41S10A5L5Range1021 (by omega) hJ hsub
        ·
          by_cases h : R < 1023
          · exact erdos1011PriceN41S10A5L5Range1022 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range1023 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_78

end ProofLab.Erdos1011N41
