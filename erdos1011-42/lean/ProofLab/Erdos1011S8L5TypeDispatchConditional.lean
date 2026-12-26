import ProofLab.Erdos1011PriceS8L5TypeBound
import ProofLab.Erdos1011SparseS8L5MoreR61J37T4Assembly
import ProofLab.Erdos1011SparseS8L5MoreR61J37T3Assembly
import ProofLab.Erdos1011SparseS8L5MoreR61J37T5Assembly
import ProofLab.Erdos1011SparseS8L5MoreR61J37T6Assembly
import ProofLab.Erdos1011LPV2S8L5Probe1R31J5T2Assembly
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T3Assembly
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T4Assembly
import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Assembly
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5Assembly
import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T2Assembly
import ProofLab.Erdos1011LPV2S8L5Probe1R31J5T3Assembly
import ProofLab.Erdos1011S8EqL5127TreeAssembly
import ProofLab.Erdos1011S8EqL5253TreeAssembly
import ProofLab.Erdos1011S8EqL5255TreeAssembly
def erdos1011OrdinaryS8L5Closed (R J t : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 R J t,r.Satisfies x) →
    (∀ j,j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
    (∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 R J t, ∀ p ∈ r.coeffs,p.1 < 4096) → False

def erdos1011SpecialS8L5Closed (R J t W smax : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011S8EqRows 5 5 40 13 R J t W smax,r.Satisfies x) →
    (∀ j,j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1)) →
    (∀ r ∈ erdos1011S8EqRows 5 5 40 13 R J t W smax, ∀ p ∈ r.coeffs,p.1 < 4096) → False


def erdos1011S8L5MissingTypes : List (Nat × Nat × Nat) := [(109,37,2), (109,37,3), (63,37,2), (63,37,3), (63,37,4), (63,37,5), (63,37,6), (63,37,7), (111,37,2), (111,37,3), (111,37,4), (125,37,2), (125,37,3), (125,37,4), (237,37,2), (111,97,2), (111,97,3), (119,97,2), (119,97,3), (127,37,2), (127,37,3), (127,97,2), (127,97,3), (127,97,4), (103,101,2), (111,101,2), (111,101,3), (111,101,4), (111,101,5), (231,101,2), (125,101,2), (125,101,3), (125,101,4), (125,101,5), (125,101,6), (237,101,2), (237,101,3), (127,101,3), (127,101,4), (127,101,5), (127,101,6), (127,101,7), (239,101,2), (239,101,3), (239,101,4), (253,101,3), (253,101,4), (239,225,2), (247,225,2), (255,225,1), (231,229,2), (231,229,3), (239,229,2), (239,229,3), (239,229,4), (253,229,2), (253,229,3), (253,229,4), (255,229,1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011_s8l5_type_dispatch_conditional (p : Nat × Nat × Nat)
    (h : p ∈ erdos1011PriceS8L5TypeBoundTypes)
    (hmissing : ∀ k ∈ erdos1011S8L5MissingTypes, erdos1011OrdinaryS8L5Closed k.1 k.2.1 k.2.2) :
    erdos1011OrdinaryS8L5Closed p.1 p.2.1 p.2.2 ∨
      (p = (127,101,2) ∧ erdos1011SpecialS8L5Closed p.1 p.2.1 p.2.2 34 6) ∨
      (p = (253,101,2) ∧ erdos1011SpecialS8L5Closed p.1 p.2.1 p.2.2 31 3) ∨
      (p = (255,101,1) ∧ erdos1011SpecialS8L5Closed p.1 p.2.1 p.2.2 30 2) := by
  simp only [erdos1011PriceS8L5TypeBoundTypes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R31J5t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R31J5t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R47J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R47J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R47J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R47J37t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R61J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R61J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R61J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R61J37t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_s8l5_R61J37t6_infeasible
  · subst p
    exact Or.inl (hmissing (109,37,2) (by decide))
  · subst p
    exact Or.inl (hmissing (109,37,3) (by decide))
  · subst p
    exact Or.inl (hmissing (63,37,2) (by decide))
  · subst p
    exact Or.inl (hmissing (63,37,3) (by decide))
  · subst p
    exact Or.inl (hmissing (63,37,4) (by decide))
  · subst p
    exact Or.inl (hmissing (63,37,5) (by decide))
  · subst p
    exact Or.inl (hmissing (63,37,6) (by decide))
  · subst p
    exact Or.inl (hmissing (63,37,7) (by decide))
  · subst p
    exact Or.inl (hmissing (111,37,2) (by decide))
  · subst p
    exact Or.inl (hmissing (111,37,3) (by decide))
  · subst p
    exact Or.inl (hmissing (111,37,4) (by decide))
  · subst p
    exact Or.inl (hmissing (125,37,2) (by decide))
  · subst p
    exact Or.inl (hmissing (125,37,3) (by decide))
  · subst p
    exact Or.inl (hmissing (125,37,4) (by decide))
  · subst p
    exact Or.inl (hmissing (237,37,2) (by decide))
  · subst p
    exact Or.inl (hmissing (111,97,2) (by decide))
  · subst p
    exact Or.inl (hmissing (111,97,3) (by decide))
  · subst p
    exact Or.inl (hmissing (119,97,2) (by decide))
  · subst p
    exact Or.inl (hmissing (119,97,3) (by decide))
  · subst p
    exact Or.inl (hmissing (127,37,2) (by decide))
  · subst p
    exact Or.inl (hmissing (127,37,3) (by decide))
  · subst p
    exact Or.inl (hmissing (127,97,2) (by decide))
  · subst p
    exact Or.inl (hmissing (127,97,3) (by decide))
  · subst p
    exact Or.inl (hmissing (127,97,4) (by decide))
  · subst p
    exact Or.inl (hmissing (103,101,2) (by decide))
  · subst p
    exact Or.inl (hmissing (111,101,2) (by decide))
  · subst p
    exact Or.inl (hmissing (111,101,3) (by decide))
  · subst p
    exact Or.inl (hmissing (111,101,4) (by decide))
  · subst p
    exact Or.inl (hmissing (111,101,5) (by decide))
  · subst p
    exact Or.inl (hmissing (231,101,2) (by decide))
  · subst p
    exact Or.inl (hmissing (125,101,2) (by decide))
  · subst p
    exact Or.inl (hmissing (125,101,3) (by decide))
  · subst p
    exact Or.inl (hmissing (125,101,4) (by decide))
  · subst p
    exact Or.inl (hmissing (125,101,5) (by decide))
  · subst p
    exact Or.inl (hmissing (125,101,6) (by decide))
  · subst p
    exact Or.inl (hmissing (237,101,2) (by decide))
  · subst p
    exact Or.inl (hmissing (237,101,3) (by decide))
  · subst p
    exact Or.inr (Or.inl ⟨rfl,erdos1011S8EqL5127_infeasible⟩)
  · subst p
    exact Or.inl (hmissing (127,101,3) (by decide))
  · subst p
    exact Or.inl (hmissing (127,101,4) (by decide))
  · subst p
    exact Or.inl (hmissing (127,101,5) (by decide))
  · subst p
    exact Or.inl (hmissing (127,101,6) (by decide))
  · subst p
    exact Or.inl (hmissing (127,101,7) (by decide))
  · subst p
    exact Or.inl (hmissing (239,101,2) (by decide))
  · subst p
    exact Or.inl (hmissing (239,101,3) (by decide))
  · subst p
    exact Or.inl (hmissing (239,101,4) (by decide))
  · subst p
    exact Or.inr (Or.inr (Or.inl ⟨rfl,erdos1011S8EqL5253_infeasible⟩))
  · subst p
    exact Or.inl (hmissing (253,101,3) (by decide))
  · subst p
    exact Or.inl (hmissing (253,101,4) (by decide))
  · subst p
    exact Or.inl (hmissing (239,225,2) (by decide))
  · subst p
    exact Or.inl (hmissing (247,225,2) (by decide))
  · subst p
    exact Or.inr (Or.inr (Or.inr (⟨rfl,erdos1011S8EqL5255_infeasible⟩)))
  · subst p
    exact Or.inl (hmissing (255,225,1) (by decide))
  · subst p
    exact Or.inl (hmissing (231,229,2) (by decide))
  · subst p
    exact Or.inl (hmissing (231,229,3) (by decide))
  · subst p
    exact Or.inl (hmissing (239,229,2) (by decide))
  · subst p
    exact Or.inl (hmissing (239,229,3) (by decide))
  · subst p
    exact Or.inl (hmissing (239,229,4) (by decide))
  · subst p
    exact Or.inl (hmissing (253,229,2) (by decide))
  · subst p
    exact Or.inl (hmissing (253,229,3) (by decide))
  · subst p
    exact Or.inl (hmissing (253,229,4) (by decide))
  · subst p
    exact Or.inl (hmissing (255,229,1) (by decide))

#print axioms erdos1011_s8l5_type_dispatch_conditional
