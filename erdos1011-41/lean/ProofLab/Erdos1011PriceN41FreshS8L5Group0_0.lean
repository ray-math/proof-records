import ProofLab.Erdos1011PriceN41FreshS8L5Range0
import ProofLab.Erdos1011PriceN41FreshS8L5Range15
import ProofLab.Erdos1011PriceN41FreshS8L5Range25
import ProofLab.Erdos1011PriceN41FreshS8L5Range31
import ProofLab.Erdos1011PriceN41FreshS8L5Range39
import ProofLab.Erdos1011PriceN41FreshS8L5Range44

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 48) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  by_cases h : R < 15
  · exact erdos1011PriceN41FreshS8L5Range0 (by omega) hJ hsub
  ·
    by_cases h : R < 25
    · exact erdos1011PriceN41FreshS8L5Range15 (by omega) hJ hsub
    ·
      by_cases h : R < 31
      · exact erdos1011PriceN41FreshS8L5Range25 (by omega) hJ hsub
      ·
        by_cases h : R < 39
        · exact erdos1011PriceN41FreshS8L5Range31 (by omega) hJ hsub
        ·
          by_cases h : R < 44
          · exact erdos1011PriceN41FreshS8L5Range39 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41FreshS8L5Range44 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group0_0

end ProofLab.Erdos1011N41
