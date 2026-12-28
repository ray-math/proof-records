import ProofLab.Erdos1011Structured
import ProofLab.Erdos1011S8EqSemanticCore

namespace ProofLab.Erdos1011N41

/-- Indicator valuation for three consecutive blocks indexed by the actual
independent-mask list. This is for the zero remaining excess (r=0) enum
case, not a proof that every structured row is satisfied. -/
def structuredIndVal (U : List Nat) (A B P : Finset Nat) (j : Nat) : Int :=
  if j < U.length then if U[j]! ∈ A then 1 else 0
  else if j < 2 * U.length then if U[j - U.length]! ∈ B then 1 else 0
  else if j < 3 * U.length then if U[j - 2 * U.length]! ∈ P then 1 else 0
  else 0

theorem structuredIndVal_a {U : List Nat} {A B P : Finset Nat}
    {j : Nat} (hj : j < U.length) :
    structuredIndVal U A B P j = if U[j]! ∈ A then 1 else 0 := by
  simp [structuredIndVal, hj]

theorem structuredIndVal_b {U : List Nat} {A B P : Finset Nat}
    {j : Nat} (hj : j < U.length) :
    structuredIndVal U A B P (U.length + j) = if U[j]! ∈ B then 1 else 0 := by
  have h1 : ¬ U.length + j < U.length := by omega
  have h2 : U.length + j < 2 * U.length := by omega
  have h3 : U.length + j - U.length = j := by omega
  simp [structuredIndVal, h1, h2, h3]

theorem structuredIndVal_p {U : List Nat} {A B P : Finset Nat}
    {j : Nat} (hj : j < U.length) :
    structuredIndVal U A B P (2 * U.length + j) = if U[j]! ∈ P then 1 else 0 := by
  have h1 : ¬ 2 * U.length + j < U.length := by omega
  have h2 : ¬ 2 * U.length + j < 2 * U.length := by omega
  have h3 : 2 * U.length + j < 3 * U.length := by omega
  have h4 : 2 * U.length + j - 2 * U.length = j := by omega
  simp [structuredIndVal, h1, h2, h3, h4]

theorem structuredIndVal_zero_one (U : List Nat) (A B P : Finset Nat) (j : Nat) :
    0 ≤ structuredIndVal U A B P j ∧ structuredIndVal U A B P j ≤ 1 := by
  unfold structuredIndVal
  split <;> rename_i h <;> split <;> omega

theorem structuredIndVal_bounds {s t S Wprime : Nat} {edges : List (Nat × Nat)}
    {excF : List Nat} (A B P : Finset Nat) (hr : (Wprime - t) - excF.sum = 0) :
    ∀ j, j < (erdos1011StructuredUb s edges t S Wprime excF).length →
      0 ≤ structuredIndVal (erdos1011IndepMasks s edges) A B P j ∧
      structuredIndVal (erdos1011IndepMasks s edges) A B P j ≤
        ((erdos1011StructuredUb s edges t S Wprime excF)[j]?.getD 0 : Int) := by
  intro j hj
  have hu : erdos1011StructuredUb s edges t S Wprime excF =
      List.replicate (3 * (erdos1011IndepMasks s edges).length) 1 := by
    simp [erdos1011StructuredUb, erdos1011StructuredUbData, hr]
  rw [hu] at hj ⊢
  have hj' : j < 3 * (erdos1011IndepMasks s edges).length := by simpa using hj
  simpa [List.getElem?_replicate, hj'] using
    structuredIndVal_zero_one (erdos1011IndepMasks s edges) A B P j

/-- The model-data list retains the input masks and their exact indices. -/
theorem modelDataAux_zipIdx (full U : List Nat) (n : Nat) :
    (erdos1011ModelDataAux full U n).map (fun d => (d.2.1, d.1)) = U.zipIdx n := by
  induction U generalizing n with
  | nil => rfl
  | cons I U ih => simp [erdos1011ModelDataAux, List.zipIdx_cons, ih]

theorem modelData_mem_index {U : List Nat} {d : Nat × Nat × List Nat × Nat}
    (hd : d ∈ erdos1011ModelDataOfU U) :
    d.1 < U.length ∧ U[d.1]! = d.2.1 := by
  have hm : (d.2.1, d.1) ∈ U.zipIdx 0 := by
    rw [← modelDataAux_zipIdx U U 0]
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  obtain ⟨_, hj, he⟩ := List.mem_zipIdx hm
  simp only [Nat.zero_add, Nat.sub_zero] at hj he
  exact ⟨hj, (getElem!_pos U d.1 hj).trans he.symm⟩

theorem modelDataAux_map_mask {α : Type} (f : Nat → α) (full U : List Nat) (n : Nat) :
    (erdos1011ModelDataAux full U n).map (fun d => f d.2.1) = U.map f := by
  induction U generalizing n with
  | nil => rfl
  | cons I U ih => simp [erdos1011ModelDataAux, ih]

theorem structuredIndVal_a_map (U : List Nat) (A B P : Finset Nat) (c : Nat → Int) :
    ((erdos1011ModelDataOfU U).map fun d => c d.2.1 * structuredIndVal U A B P d.1).sum =
      (U.map fun I => c I * (if I ∈ A then (1 : Int) else 0)).sum := by
  have he : (erdos1011ModelDataOfU U).map (fun d => c d.2.1 * structuredIndVal U A B P d.1) =
      (erdos1011ModelDataOfU U).map (fun d => c d.2.1 * (if d.2.1 ∈ A then (1 : Int) else 0)) := by
    apply List.map_congr_left
    intro d hd
    obtain ⟨hj, hmask⟩ := modelData_mem_index hd
    rw [structuredIndVal_a hj, hmask]
  rw [he]
  exact congrArg List.sum (modelDataAux_map_mask (fun I => c I * (if I ∈ A then (1 : Int) else 0)) U U 0)

theorem structuredIndVal_b_map (U : List Nat) (A B P : Finset Nat) (c : Nat → Int) :
    ((erdos1011ModelDataOfU U).map fun d => c d.2.1 * structuredIndVal U A B P (U.length + d.1)).sum =
      (U.map fun I => c I * (if I ∈ B then (1 : Int) else 0)).sum := by
  have he : (erdos1011ModelDataOfU U).map (fun d => c d.2.1 * structuredIndVal U A B P (U.length + d.1)) =
      (erdos1011ModelDataOfU U).map (fun d => c d.2.1 * (if d.2.1 ∈ B then (1 : Int) else 0)) := by
    apply List.map_congr_left
    intro d hd
    obtain ⟨hj, hmask⟩ := modelData_mem_index hd
    rw [structuredIndVal_b hj, hmask]
  rw [he]
  exact congrArg List.sum (modelDataAux_map_mask (fun I => c I * (if I ∈ B then (1 : Int) else 0)) U U 0)

theorem structuredIndVal_p_map (U : List Nat) (A B P : Finset Nat) (c : Nat → Int) :
    ((erdos1011ModelDataOfU U).map fun d => c d.2.1 * structuredIndVal U A B P (2 * U.length + d.1)).sum =
      (U.map fun I => c I * (if I ∈ P then (1 : Int) else 0)).sum := by
  have he : (erdos1011ModelDataOfU U).map (fun d => c d.2.1 * structuredIndVal U A B P (2 * U.length + d.1)) =
      (erdos1011ModelDataOfU U).map (fun d => c d.2.1 * (if d.2.1 ∈ P then (1 : Int) else 0)) := by
    apply List.map_congr_left
    intro d hd
    obtain ⟨hj, hmask⟩ := modelData_mem_index hd
    rw [structuredIndVal_p hj, hmask]
  rw [he]
  exact congrArg List.sum (modelDataAux_map_mask (fun I => c I * (if I ∈ P then (1 : Int) else 0)) U U 0)

theorem modelDataAux_mem_weight {full U : List Nat} {n : Nat}
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataAux full U n) :
    d.2.2.2 = erdos1011Weight16 d.2.1 := by
  induction U generalizing n with
  | nil => simp [erdos1011ModelDataAux] at hd
  | cons I U ih =>
      simp only [erdos1011ModelDataAux, List.mem_cons] at hd
      rcases hd with h | h
      · subst d; rfl
      · exact ih h

/-- The two cardinality sums and the three weight sums are genuine family
sums, if the families are subsets of the independent-mask list. -/
theorem structuredIndVal_a_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) (c : Nat → Int) :
    ((erdos1011ModelDataOfU U).map fun d => c d.2.1 * structuredIndVal U A B P d.1).sum =
      ∑ I ∈ A, c I := by
  rw [structuredIndVal_a_map, erdos1011_sum_map_ind_finset hU hA]

theorem structuredIndVal_b_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U) (c : Nat → Int) :
    ((erdos1011ModelDataOfU U).map fun d => c d.2.1 * structuredIndVal U A B P (U.length + d.1)).sum =
      ∑ I ∈ B, c I := by
  rw [structuredIndVal_b_map, erdos1011_sum_map_ind_finset hU hB]

theorem structuredIndVal_p_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U) (c : Nat → Int) :
    ((erdos1011ModelDataOfU U).map fun d => c d.2.1 * structuredIndVal U A B P (2 * U.length + d.1)).sum =
      ∑ I ∈ P, c I := by
  rw [structuredIndVal_p_map, erdos1011_sum_map_ind_finset hU hP]

/-- Cardinality cap rows of the structured encoding. -/
theorem structuredCapA_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) {capA : Nat}
    (hc : A.card ≤ capA) :
    (⟨(erdos1011ModelDataOfU U).map (fun d => (d.1, (1 : Int))), none, some capA⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  have hs := structuredIndVal_a_sum (A := A) (B := B) (P := P) hU hA (fun _ => 1)
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    true_and, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def]
  simpa using (show ((erdos1011ModelDataOfU U).map fun d => (1 : Int) * structuredIndVal U A B P d.1).sum ≤ (capA : Int) by
    rw [hs]; simpa using (show (A.card : Int) ≤ capA by exact_mod_cast hc))

theorem structuredCapB_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U) {capB : Nat}
    (hc : B.card ≤ capB) :
    (⟨(erdos1011ModelDataOfU U).map (fun d => (U.length + d.1, (1 : Int))), none, some capB⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  have hs := structuredIndVal_b_sum (A := A) (B := B) (P := P) hU hB (fun _ => 1)
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    true_and, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def]
  simpa using (show ((erdos1011ModelDataOfU U).map fun d => (1 : Int) * structuredIndVal U A B P (U.length + d.1)).sum ≤ (capB : Int) by
    rw [hs]; simpa using (show (B.card : Int) ≤ capB by exact_mod_cast hc))

theorem structured_a_weight_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) :
    ((erdos1011ModelDataOfU U).map fun d => (d.2.2.2 : Int) * structuredIndVal U A B P d.1).sum =
      ∑ I ∈ A, (erdos1011Weight16 I : Int) := by
  have he : (erdos1011ModelDataOfU U).map (fun d => (d.2.2.2 : Int) * structuredIndVal U A B P d.1) =
      (erdos1011ModelDataOfU U).map (fun d => (erdos1011Weight16 d.2.1 : Int) * structuredIndVal U A B P d.1) := by
    apply List.map_congr_left
    intro d hd
    rw [modelDataAux_mem_weight hd]
  rw [he]
  exact structuredIndVal_a_sum (A := A) (B := B) (P := P) hU hA (fun I => (erdos1011Weight16 I : Int))

theorem structured_b_weight_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U) :
    ((erdos1011ModelDataOfU U).map fun d => (d.2.2.2 : Int) * structuredIndVal U A B P (U.length + d.1)).sum =
      ∑ I ∈ B, (erdos1011Weight16 I : Int) := by
  have he : (erdos1011ModelDataOfU U).map (fun d => (d.2.2.2 : Int) * structuredIndVal U A B P (U.length + d.1)) =
      (erdos1011ModelDataOfU U).map (fun d => (erdos1011Weight16 d.2.1 : Int) * structuredIndVal U A B P (U.length + d.1)) := by
    apply List.map_congr_left
    intro d hd
    rw [modelDataAux_mem_weight hd]
  rw [he]
  exact structuredIndVal_b_sum (A := A) (B := B) (P := P) hU hB (fun I => (erdos1011Weight16 I : Int))

theorem structured_p_weight_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U) :
    ((erdos1011ModelDataOfU U).map fun d => (d.2.2.2 : Int) * structuredIndVal U A B P (2 * U.length + d.1)).sum =
      ∑ I ∈ P, (erdos1011Weight16 I : Int) := by
  have he : (erdos1011ModelDataOfU U).map (fun d => (d.2.2.2 : Int) * structuredIndVal U A B P (2 * U.length + d.1)) =
      (erdos1011ModelDataOfU U).map (fun d => (erdos1011Weight16 d.2.1 : Int) * structuredIndVal U A B P (2 * U.length + d.1)) := by
    apply List.map_congr_left
    intro d hd
    rw [modelDataAux_mem_weight hd]
  rw [he]
  exact structuredIndVal_p_sum (A := A) (B := B) (P := P) hU hP (fun I => (erdos1011Weight16 I : Int))

theorem structuredWeightA_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) {t : Nat}
    (hc : (t : Int) ≤ ∑ I ∈ A, (erdos1011Weight16 I : Int)) :
    (⟨(erdos1011ModelDataOfU U).map (fun d => (d.1, (d.2.2.2 : Int))), some t, none⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def]
  rw [structured_a_weight_sum hU hA]
  intro b hb; subst b; exact hc

theorem structuredWeightB_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U) {t : Nat}
    (hc : (t : Int) ≤ ∑ I ∈ B, (erdos1011Weight16 I : Int)) :
    (⟨(erdos1011ModelDataOfU U).map (fun d => (U.length + d.1, (d.2.2.2 : Int))), some t, none⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def]
  rw [structured_b_weight_sum hU hB]
  intro b hb; subst b; exact hc

theorem structuredWeightP_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U) {Wprime : Nat}
    (hc : (∑ I ∈ P, (erdos1011Weight16 I : Int)) = Wprime) :
    (⟨(erdos1011ModelDataOfU U).map (fun d => (2 * U.length + d.1, (d.2.2.2 : Int))), some Wprime, some Wprime⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  simp only [Erdos1011Row.Satisfies, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def]
  rw [structured_p_weight_sum hU hP, hc]
  constructor <;> intro b hb <;> subst b <;> exact le_rfl

#print axioms structuredWeightA_row
#print axioms structuredWeightB_row
#print axioms structuredWeightP_row
#print axioms structuredCapA_row
#print axioms structuredCapB_row
#print axioms structuredIndVal_a_sum
#print axioms structuredIndVal_b_sum
#print axioms structuredIndVal_p_sum
#print axioms modelDataAux_mem_weight
#print axioms modelDataAux_zipIdx
#print axioms modelData_mem_index
#print axioms structuredIndVal_a_map
#print axioms structuredIndVal_a
#print axioms structuredIndVal_b
#print axioms structuredIndVal_p
#print axioms structuredIndVal_bounds
end ProofLab.Erdos1011N41
