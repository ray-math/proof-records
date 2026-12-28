import ProofLab.Erdos1011PriceN41S10A5L7Range991J0
import ProofLab.Erdos1011PriceN41S10A5L7Range991J1
import ProofLab.Erdos1011PriceN41S10A5L7Range991J2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Range991 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 464
  · exact erdos1011PriceN41S10A5L7Range991J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 964
    · exact erdos1011PriceN41S10A5L7Range991J1 hR hJ (by omega) hsub
    ·
      exact erdos1011PriceN41S10A5L7Range991J2 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A5L7Range991

end ProofLab.Erdos1011N41
