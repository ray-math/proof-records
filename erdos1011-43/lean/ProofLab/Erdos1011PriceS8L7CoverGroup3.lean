import ProofLab.Erdos1011PriceS8L7CoverBase
import ProofLab.Erdos1011PriceS8L7Range127
import ProofLab.Erdos1011PriceS8L7Range141
import ProofLab.Erdos1011PriceS8L7Range151
import ProofLab.Erdos1011PriceS8L7Range158

theorem erdos1011PriceS8L7Range127LiftBad :
    erdos1011PriceS8L7Range127Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range127Lift {R J : Nat}
    (hR : 127 ≤ R ∧ R < 141) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range127Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range127Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range127LiftBad _ hbad))

theorem erdos1011PriceS8L7Range141LiftBad :
    erdos1011PriceS8L7Range141Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range141Lift {R J : Nat}
    (hR : 141 ≤ R ∧ R < 151) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range141Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range141Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range141LiftBad _ hbad))

theorem erdos1011PriceS8L7Range151LiftBad :
    erdos1011PriceS8L7Range151Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range151Lift {R J : Nat}
    (hR : 151 ≤ R ∧ R < 158) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range151Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range151Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range151LiftBad _ hbad))

theorem erdos1011PriceS8L7Range158LiftBad :
    erdos1011PriceS8L7Range158Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range158Lift {R J : Nat}
    (hR : 158 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range158Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range158Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range158LiftBad _ hbad))

theorem erdos1011PriceS8L7CoverGroup3 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  by_cases h : R < 141
  · exact erdos1011PriceS8L7Range127Lift (by omega) hJ hsub
  ·
    by_cases h : R < 151
    · exact erdos1011PriceS8L7Range141Lift (by omega) hJ hsub
    ·
      by_cases h : R < 158
      · exact erdos1011PriceS8L7Range151Lift (by omega) hJ hsub
      ·
        exact erdos1011PriceS8L7Range158Lift (by omega) hJ hsub

#print axioms erdos1011PriceS8L7CoverGroup3
