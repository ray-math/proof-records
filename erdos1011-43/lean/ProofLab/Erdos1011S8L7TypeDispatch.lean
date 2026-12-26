import ProofLab.Erdos1011PriceS8L7TypeBound
import ProofLab.Erdos1011LPV2S8L7Batch2R63J21T4Assembly
import ProofLab.Erdos1011LPV2S8L7Batch3R215J149T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch3R191J149T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch3R159J149T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch3R245J149T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4Assembly
import ProofLab.Erdos1011LPV2S8L7MultiPilotR119J21T3Assembly
import ProofLab.Erdos1011LPV2S8L7Batch1R117J21T3Assembly
import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch1R117J21T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch2R215J21T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch3R247J149T3Assembly
import ProofLab.Erdos1011LPV2S8L7Batch1R63J21T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch1R87J21T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch2R127J21T3Assembly
import ProofLab.Erdos1011LPV2S8L7Batch1R87J21T3Assembly
import ProofLab.Erdos1011LPV2S8L7Batch2R127J21T2Assembly
import ProofLab.Erdos1011LPV2S8L7Batch1R63J21T3Assembly
import ProofLab.Erdos1011LPV2S8L7PilotR55J21T2Assembly
import ProofLab.Erdos1011S8EqL7247TreeAssembly
import ProofLab.Erdos1011S8EqL7255TreeAssembly

def erdos1011OrdinaryS8L7Closed (R J t : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 R J t,r.Satisfies x) →
    (∀ j,j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
    (∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 R J t, ∀ p ∈ r.coeffs,p.1 < 4096) → False

def erdos1011SpecialS8L7Closed (R J t W smax : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011S8EqRows 7 4 40 13 R J t W smax,r.Satisfies x) →
    (∀ j,j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1)) →
    (∀ r ∈ erdos1011S8EqRows 7 4 40 13 R J t W smax, ∀ p ∈ r.coeffs,p.1 < 4096) → False

theorem erdos1011_s8l7_type_dispatch (p : Nat × Nat × Nat)
    (h : p ∈ erdos1011PriceS8L7TypeBoundTypes) :
    erdos1011OrdinaryS8L7Closed p.1 p.2.1 p.2.2 ∨
      (p = (247,149,2) ∧ erdos1011SpecialS8L7Closed p.1 p.2.1 p.2.2 30 2) ∨
      (p = (255,149,1) ∧ erdos1011SpecialS8L7Closed p.1 p.2.1 p.2.2 29 1) := by
  simp only [erdos1011PriceS8L7TypeBoundTypes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R55J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R87J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R87J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R117J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R117J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R63J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R63J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R63J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R119J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R119J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R119J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R215J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R127J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R127J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R159J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R215J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R245J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R191J149t2_infeasible
  · subst p
    exact Or.inr (Or.inl ⟨rfl,erdos1011S8EqL7247_infeasible⟩)
  · subst p
    exact Or.inl erdos1011_lp_s8l7_R247J149t3_infeasible
  · subst p
    exact Or.inr (Or.inr ⟨rfl,erdos1011S8EqL7255_infeasible⟩)

#print axioms erdos1011_s8l7_type_dispatch
