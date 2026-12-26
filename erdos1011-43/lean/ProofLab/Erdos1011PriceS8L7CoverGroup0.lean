import ProofLab.Erdos1011PriceS8L7CoverBase
import ProofLab.Erdos1011PriceS8L7Range0
import ProofLab.Erdos1011PriceS8L7Range16
import ProofLab.Erdos1011PriceS8L7Range32
import ProofLab.Erdos1011PriceS8L7Range47

theorem erdos1011PriceS8L7Range0LiftBad :
    erdos1011PriceS8L7Range0Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range0Lift {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range0Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range0Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range0LiftBad _ hbad))

theorem erdos1011PriceS8L7Range16LiftBad :
    erdos1011PriceS8L7Range16Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range16Lift {R J : Nat}
    (hR : 16 ≤ R ∧ R < 32) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range16Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range16Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range16LiftBad _ hbad))

theorem erdos1011PriceS8L7Range32LiftBad :
    erdos1011PriceS8L7Range32Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range32Lift {R J : Nat}
    (hR : 32 ≤ R ∧ R < 47) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range32Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range32Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range32LiftBad _ hbad))

theorem erdos1011PriceS8L7Range47LiftBad :
    erdos1011PriceS8L7Range47Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range47Lift {R J : Nat}
    (hR : 47 ≤ R ∧ R < 52) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range47Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range47Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range47LiftBad _ hbad))

theorem erdos1011PriceS8L7CoverGroup0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 52) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  by_cases h : R < 16
  · exact erdos1011PriceS8L7Range0Lift (by omega) hJ hsub
  ·
    by_cases h : R < 32
    · exact erdos1011PriceS8L7Range16Lift (by omega) hJ hsub
    ·
      by_cases h : R < 47
      · exact erdos1011PriceS8L7Range32Lift (by omega) hJ hsub
      ·
        exact erdos1011PriceS8L7Range47Lift (by omega) hJ hsub

#print axioms erdos1011PriceS8L7CoverGroup0
