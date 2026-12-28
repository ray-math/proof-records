import ProofLab.Erdos1011N41StructuredInter

namespace ProofLab.Erdos1011N41

theorem modelDataAux_filtered_map (full U : List Nat) (n : Nat)
    (p : Nat → Bool) (f : Nat → Int) :
    ((erdos1011ModelDataAux full U n).filterMap
      (fun d => if p d.2.1 then some (f d.2.1) else none)) =
    (U.filter p).map f := by
  induction U generalizing n with
  | nil => rfl
  | cons I U ih =>
    by_cases hp : p I = true <;> simp [erdos1011ModelDataAux, hp, ih]

theorem structured_filterMap_sum {D : Erdos1011ModelData}
    (p : Nat → Bool) (idx : Nat × Nat × List Nat × Nat → Nat)
    (v : Nat → Int) (f : Nat → Int)
    (h : ∀ d ∈ D, v (idx d) = f d.2.1) :
    ((D.filterMap (fun d => if p d.2.1 then some (idx d, (1 : Int)) else none)).map
      (fun q => q.2 * v q.1)).sum =
    (D.filterMap (fun d => if p d.2.1 then some (f d.2.1) else none)).sum := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    have hd := h d (by simp)
    have hD : ∀ d ∈ D, v (idx d) = f d.2.1 := by
      intro x hx; exact h x (by simp [hx])
    by_cases hp : p d.2.1 = true <;> simp [hp, hd, ih hD]

theorem structured_coverageA_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) (p : Nat → Bool)
    (hcover : 1 ≤ (A.filter fun I => p I = true).card) :
    (⟨(erdos1011ModelDataOfU U).filterMap
      (fun d => if p d.2.1 then some (d.1, (1 : Int)) else none),
      some 1, none⟩ : Erdos1011Row).Satisfies (structuredIndVal U A B P) := by
  have he := structured_filterMap_sum (D := erdos1011ModelDataOfU U) p
    (fun d => d.1) (structuredIndVal U A B P) (fun I => if I ∈ A then 1 else 0) (by
      intro d hd
      obtain ⟨hj, hm⟩ := modelData_mem_index hd
      rw [structuredIndVal_a hj, hm])
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum]
  rw [he, erdos1011ModelDataOfU, modelDataAux_filtered_map U U 0 p (fun I => if I ∈ A then 1 else 0),
    erdos1011_sum_filter_ind_card hU hA]
  intro b hb; subst b; exact_mod_cast hcover

theorem structured_coverageB_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U) (p : Nat → Bool)
    (hcover : 1 ≤ (B.filter fun I => p I = true).card) :
    (⟨(erdos1011ModelDataOfU U).filterMap
      (fun d => if p d.2.1 then some (U.length+d.1, (1 : Int)) else none),
      some 1, none⟩ : Erdos1011Row).Satisfies (structuredIndVal U A B P) := by
  have he := structured_filterMap_sum (D := erdos1011ModelDataOfU U) p
    (fun d => U.length+d.1) (structuredIndVal U A B P) (fun I => if I ∈ B then 1 else 0) (by
      intro d hd
      obtain ⟨hj, hm⟩ := modelData_mem_index hd
      rw [structuredIndVal_b hj, hm])
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum]
  rw [he, erdos1011ModelDataOfU, modelDataAux_filtered_map U U 0 p (fun I => if I ∈ B then 1 else 0),
    erdos1011_sum_filter_ind_card hU hB]
  intro b hb; subst b; exact_mod_cast hcover

#print axioms modelDataAux_filtered_map
#print axioms structured_filterMap_sum
#print axioms structured_coverageA_row
#print axioms structured_coverageB_row
end ProofLab.Erdos1011N41
