import ProofLab.Erdos1011PriceS8L7CoverGroup0
import ProofLab.Erdos1011PriceS8L7CoverGroup1
import ProofLab.Erdos1011PriceS8L7CoverGroup2
import ProofLab.Erdos1011PriceS8L7CoverGroup3
import ProofLab.Erdos1011PriceS8L7CoverGroup4
import ProofLab.Erdos1011PriceS8L7CoverGroup5
import ProofLab.Erdos1011PriceS8L7CoverGroup6
import ProofLab.Erdos1011PriceS8L7CoverGroup7
import ProofLab.Erdos1011PriceS8L7CoverGroup8

theorem erdos1011PriceS8L7Cover {R J : Nat}
    (hR : 0 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  by_cases h : R < 52
  · exact erdos1011PriceS8L7CoverGroup0 (by omega) hJ hsub
  ·
    by_cases h : R < 95
    · exact erdos1011PriceS8L7CoverGroup1 (by omega) hJ hsub
    ·
      by_cases h : R < 127
      · exact erdos1011PriceS8L7CoverGroup2 (by omega) hJ hsub
      ·
        by_cases h : R < 166
        · exact erdos1011PriceS8L7CoverGroup3 (by omega) hJ hsub
        ·
          by_cases h : R < 187
          · exact erdos1011PriceS8L7CoverGroup4 (by omega) hJ hsub
          ·
            by_cases h : R < 212
            · exact erdos1011PriceS8L7CoverGroup5 (by omega) hJ hsub
            ·
              by_cases h : R < 229
              · exact erdos1011PriceS8L7CoverGroup6 (by omega) hJ hsub
              ·
                by_cases h : R < 246
                · exact erdos1011PriceS8L7CoverGroup7 (by omega) hJ hsub
                ·
                  exact erdos1011PriceS8L7CoverGroup8 (by omega) hJ hsub

#print axioms erdos1011PriceS8L7Cover
