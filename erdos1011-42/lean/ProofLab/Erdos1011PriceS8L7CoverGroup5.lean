import ProofLab.Erdos1011PriceS8L7CoverBase
import ProofLab.Erdos1011PriceS8L7Range187
import ProofLab.Erdos1011PriceS8L7Range191
import ProofLab.Erdos1011PriceS8L7Range199
import ProofLab.Erdos1011PriceS8L7Range206

theorem erdos1011PriceS8L7Range187LiftBad :
    erdos1011PriceS8L7Range187Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range187Lift {R J : Nat}
    (hR : 187 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range187Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range187Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range187LiftBad _ hbad))

theorem erdos1011PriceS8L7Range191LiftBad :
    erdos1011PriceS8L7Range191Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range191Lift {R J : Nat}
    (hR : 191 ≤ R ∧ R < 199) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range191Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range191Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range191LiftBad _ hbad))

theorem erdos1011PriceS8L7Range199LiftBad :
    erdos1011PriceS8L7Range199Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range199Lift {R J : Nat}
    (hR : 199 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range199Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range199Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range199LiftBad _ hbad))

theorem erdos1011PriceS8L7Range206LiftBad :
    erdos1011PriceS8L7Range206Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range206Lift {R J : Nat}
    (hR : 206 ≤ R ∧ R < 212) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range206Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range206Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range206LiftBad _ hbad))

theorem erdos1011PriceS8L7CoverGroup5 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 212) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  by_cases h : R < 191
  · exact erdos1011PriceS8L7Range187Lift (by omega) hJ hsub
  ·
    by_cases h : R < 199
    · exact erdos1011PriceS8L7Range191Lift (by omega) hJ hsub
    ·
      by_cases h : R < 206
      · exact erdos1011PriceS8L7Range199Lift (by omega) hJ hsub
      ·
        exact erdos1011PriceS8L7Range206Lift (by omega) hJ hsub

#print axioms erdos1011PriceS8L7CoverGroup5
