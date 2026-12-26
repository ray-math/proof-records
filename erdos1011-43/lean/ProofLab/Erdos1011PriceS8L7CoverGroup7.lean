import ProofLab.Erdos1011PriceS8L7CoverBase
import ProofLab.Erdos1011PriceS8L7Range229
import ProofLab.Erdos1011PriceS8L7Range234
import ProofLab.Erdos1011PriceS8L7Range238
import ProofLab.Erdos1011PriceS8L7Range242

theorem erdos1011PriceS8L7Range229LiftBad :
    erdos1011PriceS8L7Range229Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range229Lift {R J : Nat}
    (hR : 229 ≤ R ∧ R < 234) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range229Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range229Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range229LiftBad _ hbad))

theorem erdos1011PriceS8L7Range234LiftBad :
    erdos1011PriceS8L7Range234Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range234Lift {R J : Nat}
    (hR : 234 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range234Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range234Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range234LiftBad _ hbad))

theorem erdos1011PriceS8L7Range238LiftBad :
    erdos1011PriceS8L7Range238Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range238Lift {R J : Nat}
    (hR : 238 ≤ R ∧ R < 242) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range238Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range238Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range238LiftBad _ hbad))

theorem erdos1011PriceS8L7Range242LiftBad :
    erdos1011PriceS8L7Range242Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range242Lift {R J : Nat}
    (hR : 242 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range242Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range242Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range242LiftBad _ hbad))

theorem erdos1011PriceS8L7CoverGroup7 {R J : Nat}
    (hR : 229 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  by_cases h : R < 234
  · exact erdos1011PriceS8L7Range229Lift (by omega) hJ hsub
  ·
    by_cases h : R < 238
    · exact erdos1011PriceS8L7Range234Lift (by omega) hJ hsub
    ·
      by_cases h : R < 242
      · exact erdos1011PriceS8L7Range238Lift (by omega) hJ hsub
      ·
        exact erdos1011PriceS8L7Range242Lift (by omega) hJ hsub

#print axioms erdos1011PriceS8L7CoverGroup7
