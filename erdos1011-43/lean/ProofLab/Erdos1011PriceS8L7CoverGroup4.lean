import ProofLab.Erdos1011PriceS8L7CoverBase
import ProofLab.Erdos1011PriceS8L7Range166
import ProofLab.Erdos1011PriceS8L7Range172
import ProofLab.Erdos1011PriceS8L7Range178
import ProofLab.Erdos1011PriceS8L7Range183

theorem erdos1011PriceS8L7Range166LiftBad :
    erdos1011PriceS8L7Range166Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range166Lift {R J : Nat}
    (hR : 166 ≤ R ∧ R < 172) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range166Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range166Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range166LiftBad _ hbad))

theorem erdos1011PriceS8L7Range172LiftBad :
    erdos1011PriceS8L7Range172Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range172Lift {R J : Nat}
    (hR : 172 ≤ R ∧ R < 178) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range172Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range172Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range172LiftBad _ hbad))

theorem erdos1011PriceS8L7Range178LiftBad :
    erdos1011PriceS8L7Range178Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range178Lift {R J : Nat}
    (hR : 178 ≤ R ∧ R < 183) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range178Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range178Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range178LiftBad _ hbad))

theorem erdos1011PriceS8L7Range183LiftBad :
    erdos1011PriceS8L7Range183Bad.all (fun p => decide (p ∈ erdos1011PriceS8L7CoverBad)) = true := by
  decide +kernel

theorem erdos1011PriceS8L7Range183Lift {R J : Nat}
    (hR : 183 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L7Range183Witness hR hJ hsub
  refine ⟨a,b,bound,ha,hb,hrow,?_⟩
  rcases hcase with hgood | hbad
  · exact Or.inl (by simpa only [erdos1011PriceS8L7Range183Limit, erdos1011PriceS8L7CoverLimit] using hgood)
  · exact Or.inr (of_decide_eq_true (List.all_eq_true.mp erdos1011PriceS8L7Range183LiftBad _ hbad))

theorem erdos1011PriceS8L7CoverGroup4 {R J : Nat}
    (hR : 166 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L7CoverLimit R ∨ (R,J) ∈ erdos1011PriceS8L7CoverBad) := by
  by_cases h : R < 172
  · exact erdos1011PriceS8L7Range166Lift (by omega) hJ hsub
  ·
    by_cases h : R < 178
    · exact erdos1011PriceS8L7Range172Lift (by omega) hJ hsub
    ·
      by_cases h : R < 183
      · exact erdos1011PriceS8L7Range178Lift (by omega) hJ hsub
      ·
        exact erdos1011PriceS8L7Range183Lift (by omega) hJ hsub

#print axioms erdos1011PriceS8L7CoverGroup4
