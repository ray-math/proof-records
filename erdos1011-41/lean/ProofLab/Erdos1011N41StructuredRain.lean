import ProofLab.Erdos1011N41StructuredCoverage

namespace ProofLab.Erdos1011N41

theorem structured_list_sum_nonneg (L : List Nat) (f : Nat → Int)
    (hn : ∀ i ∈ L, 0 ≤ f i) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hn a (by simp)
    have hL := ih (fun j hj => hn j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem structured_list_sum_witness (L : List Nat) (f : Nat → Int)
    (hn : ∀ i ∈ L, 0 ≤ f i) {j : Nat} (hj : j ∈ L) (hw : 1 ≤ f j) :
    1 ≤ (L.map f).sum := by
  induction L with
  | nil => simp at hj
  | cons a L ih =>
    have ha := hn a (by simp)
    have hL : ∀ i ∈ L, 0 ≤ f i := fun i hi => hn i (by simp [hi])
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at hj ⊢
    rcases hj with h | h
    · subst a
      have hs := structured_list_sum_nonneg L f hL
      omega
    · have hs := ih hL h
      omega

theorem structured_rainbowA_row (U : List Nat) (A B P : Finset Nat) (fam : Nat)
    (hw : ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ A) :
    (⟨((List.range U.length).filter (fun i => fam.testBit i)).map
      (fun i => (i, (1 : Int))), some 1, none⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  obtain ⟨j, hj, hf, ha⟩ := hw
  have hm : j ∈ (List.range U.length).filter (fun i => fam.testBit i) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, hf⟩
  have h1 : 1 ≤ structuredIndVal U A B P j := by rw [structuredIndVal_a hj]; rw [ite_eq_left ha]
  have hs := structured_list_sum_witness _ (structuredIndVal U A B P)
    (fun i hi => (structuredIndVal_zero_one U A B P i).1) hm h1
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def, one_mul]
  intro b hb; subst b; exact hs

theorem structured_rainbowB_row (U : List Nat) (A B P : Finset Nat) (fam : Nat)
    (hw : ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ B) :
    (⟨((List.range U.length).filter (fun i => fam.testBit i)).map
      (fun i => (U.length+i, (1 : Int))), some 1, none⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  obtain ⟨j, hj, hf, ha⟩ := hw
  have hm : j ∈ (List.range U.length).filter (fun i => fam.testBit i) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, hf⟩
  have h1 : 1 ≤ structuredIndVal U A B P (U.length+j) := by rw [structuredIndVal_b hj]; rw [ite_eq_left ha]
  have hs := structured_list_sum_witness _ (fun i => structuredIndVal U A B P (U.length+i))
    (fun i hi => (structuredIndVal_zero_one U A B P (U.length+i)).1) hm h1
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum, List.map_map, Function.comp_def, one_mul]
  intro b hb; subst b; exact hs

theorem structured_minimal_row (U : List Nat) (A B P : Finset Nat)
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataOfU U)
    (subSMask : Nat)
    (hw : d.2.1 ∈ P → ∃ j, j ∈ d.2.2.1 ∧ j < U.length ∧ subSMask.testBit j = true ∧ U[j]! ∈ B) :
    (⟨((d.2.2.1.filter fun j => subSMask.testBit j).map (fun j => (U.length+j, (1 : Int)))) ++
        [(2*U.length+d.1, (-1 : Int))], some 0, none⟩ : Erdos1011Row).Satisfies
        (structuredIndVal U A B P) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.map_map, Function.comp_def, one_mul, neg_mul]
  rw [structuredIndVal_p hj, hm]
  intro b hb; subst b
  by_cases hp : d.2.1 ∈ P
  · obtain ⟨j, hji, hjU, hbit, hB⟩ := hw hp
    have hjm : j ∈ d.2.2.1.filter (fun i => subSMask.testBit i) :=
      List.mem_filter.mpr ⟨hji,hbit⟩
    have h1 : 1 ≤ structuredIndVal U A B P (U.length+j) := by rw [structuredIndVal_b hjU]; rw [ite_eq_left hB]
    have hs := structured_list_sum_witness _ (fun i => structuredIndVal U A B P (U.length+i))
      (fun i hi => (structuredIndVal_zero_one U A B P (U.length+i)).1) hjm h1
    simp only [ite_eq_left hp]
    omega
  · have hs := structured_list_sum_nonneg (d.2.2.1.filter fun i => subSMask.testBit i)
      (fun i => structuredIndVal U A B P (U.length+i))
      (fun i hi => (structuredIndVal_zero_one U A B P (U.length+i)).1)
    simp only [ite_eq_right hp, neg_zero, add_zero]
    exact hs

#print axioms structured_list_sum_nonneg
#print axioms structured_list_sum_witness
#print axioms structured_rainbowA_row
#print axioms structured_rainbowB_row
#print axioms structured_minimal_row
end ProofLab.Erdos1011N41
