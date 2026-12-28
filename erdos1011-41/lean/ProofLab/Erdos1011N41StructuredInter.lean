import ProofLab.Erdos1011N41StructuredValuation

namespace ProofLab.Erdos1011N41

theorem modelDataAux_mem_inter {full U : List Nat} {n : Nat}
    {d : Nat × Nat × List Nat × Nat}
    (hd : d ∈ erdos1011ModelDataAux full U n) :
    d.2.2.1 = erdos1011InterOf d.2.1 full 0 := by
  induction U generalizing n with
  | nil => simp [erdos1011ModelDataAux] at hd
  | cons I U ih =>
    simp only [erdos1011ModelDataAux, List.mem_cons] at hd
    rcases hd with he | hd
    · subst d
      rfl
    · exact ih hd

theorem structured_inter_sum (I : Nat) (U : List Nat) (n : Nat)
    (f : Nat → Int) (g : Nat → Int)
    (h : ∀ j (hj : j < U.length), f (n+j) = g U[j]) :
    ((erdos1011InterOf I U n).map f).sum =
      (U.map (fun J => if I &&& J != 0 then g J else 0)).sum := by
  induction U generalizing n with
  | nil => rfl
  | cons J U ih =>
    have h0 : f n = g J := by
      have hh := h 0 (by simp)
      change f (n + 0) = g J at hh
      simpa using hh
    have hs : ∀ j (hj : j < U.length), f (n+1+j) = g U[j] := by
      intro j hj
      have he : j+1 < (J::U).length := by simp; omega
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j+1) he
    by_cases hz : I &&& J = 0
    · simp [erdos1011InterOf, hz, ih (n+1) hs]
    · simp [erdos1011InterOf, hz, h0, ih (n+1) hs]

theorem structured_a_inter_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) (I : Nat) :
    ((erdos1011InterOf I U 0).map (structuredIndVal U A B P)).sum =
      ∑ J ∈ A, (if I &&& J != 0 then (1 : Int) else 0) := by
  have he := structured_inter_sum I U 0 (structuredIndVal U A B P)
    (fun J => if J ∈ A then 1 else 0) (by
      intro j hj
      simpa [getElem!_pos U j hj] using
        (structuredIndVal_a (A := A) (B := B) (P := P) hj))
  rw [he]
  have hm : (U.map fun J => if I &&& J != 0 then (if J ∈ A then (1 : Int) else 0) else 0) =
      U.map (fun J => (if I &&& J != 0 then (1 : Int) else 0) * (if J ∈ A then 1 else 0)) := by
    apply List.map_congr_left
    intro J hJ
    split <;> simp_all
  rw [hm, erdos1011_sum_map_ind_finset hU hA]

theorem structured_b_inter_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U) (I : Nat) :
    ((erdos1011InterOf I U 0).map (fun j => structuredIndVal U A B P (U.length+j))).sum =
      ∑ J ∈ B, (if I &&& J != 0 then (1 : Int) else 0) := by
  have he := structured_inter_sum I U 0 (fun j => structuredIndVal U A B P (U.length+j))
    (fun J => if J ∈ B then 1 else 0) (by
      intro j hj
      simpa [getElem!_pos U j hj] using
        (structuredIndVal_b (A := A) (B := B) (P := P) hj))
  rw [he]
  have hm : (U.map fun J => if I &&& J != 0 then (if J ∈ B then (1 : Int) else 0) else 0) =
      U.map (fun J => (if I &&& J != 0 then (1 : Int) else 0) * (if J ∈ B then 1 else 0)) := by
    apply List.map_congr_left
    intro J hJ
    split <;> simp_all
  rw [hm, erdos1011_sum_map_ind_finset hU hB]

theorem structured_p_inter_sum {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U) (I : Nat) :
    ((erdos1011InterOf I U 0).map (fun j => structuredIndVal U A B P (2*U.length+j))).sum =
      ∑ J ∈ P, (if I &&& J != 0 then (1 : Int) else 0) := by
  have he := structured_inter_sum I U 0 (fun j => structuredIndVal U A B P (2*U.length+j))
    (fun J => if J ∈ P then 1 else 0) (by
      intro j hj
      simpa [getElem!_pos U j hj] using
        (structuredIndVal_p (A := A) (B := B) (P := P) hj))
  rw [he]
  have hm : (U.map fun J => if I &&& J != 0 then (if J ∈ P then (1 : Int) else 0) else 0) =
      U.map (fun J => (if I &&& J != 0 then (1 : Int) else 0) * (if J ∈ P then 1 else 0)) := by
    apply List.map_congr_left
    intro J hJ
    split <;> simp_all
  rw [hm, erdos1011_sum_map_ind_finset hU hP]


theorem structured_sum_neg (L : List Nat) (f : Nat → Int) :
    (L.map (fun j => -f j)).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; omega

theorem structured_dc_rows {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hA : ∀ I ∈ A, I ∈ U) (hB : ∀ I ∈ B, I ∈ U)
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataOfU U)
    {capA capB : Nat}
    (hda : d.2.1 ∈ A → (erdos1011Weight16 d.2.1 : Int) ≤
      ∑ J ∈ B, (if d.2.1 &&& J != 0 then (1 : Int) else 0))
    (hdb : d.2.1 ∈ B → (erdos1011Weight16 d.2.1 : Int) ≤
      ∑ J ∈ A, (if d.2.1 &&& J != 0 then (1 : Int) else 0))
    (hca : (∑ J ∈ A, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) ≤ capA)
    (hcb : (∑ J ∈ B, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) ≤ capB) :
    ∀ row ∈
      ([⟨(d.1, (d.2.2.2 : Int)) :: d.2.2.1.map (fun j => (U.length + j, (-1 : Int))), none, some 0⟩,
        ⟨d.2.2.1.map (fun j => (j, (-1 : Int))) ++ [(U.length + d.1, (d.2.2.2 : Int))], none, some 0⟩,
        ⟨d.2.2.1.map (fun j => (U.length + j, (1 : Int))), none, some capB⟩,
        ⟨d.2.2.1.map (fun j => (j, (1 : Int))), none, some capA⟩] : List Erdos1011Row),
      row.Satisfies (structuredIndVal U A B P) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  have hi := modelDataAux_mem_inter hd
  have hw := modelDataAux_mem_weight hd
  have ha := structured_a_inter_sum (B := B) (P := P) hU hA d.2.1
  have hb := structured_b_inter_sum (A := A) (P := P) hU hB d.2.1
  rw [← hi] at ha hb
  have hzA : 0 ≤ ∑ J ∈ A, (if d.2.1 &&& J != 0 then (1 : Int) else 0) :=
    Finset.sum_nonneg (fun J hJ => by split <;> omega)
  have hzB : 0 ≤ ∑ J ∈ B, (if d.2.1 &&& J != 0 then (1 : Int) else 0) :=
    Finset.sum_nonneg (fun J hJ => by split <;> omega)
  intro row hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr <;> subst row
  · simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
      true_and, Option.mem_some_iff, erdos1011RowSum, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, neg_mul, one_mul, structured_sum_neg]
    rw [hb, hw, structuredIndVal_a hj, hm]
    intro b h; subst b
    split <;> rename_i he
    · have h := hda he
      simp only [mul_one]; omega
    · simp only [mul_zero]; omega
  · simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
      true_and, Option.mem_some_iff, erdos1011RowSum, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, neg_mul, one_mul, structured_sum_neg]
    rw [ha, hw, structuredIndVal_b hj, hm]
    intro b h; subst b
    split <;> rename_i he
    · have h := hdb he
      simp only [mul_one]; omega
    · simp only [mul_zero]; omega
  · simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
      true_and, Option.mem_some_iff, erdos1011RowSum, List.map_map,
      Function.comp_def, one_mul]
    rw [hb]
    intro b h; subst b; exact hcb
  · simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
      true_and, Option.mem_some_iff, erdos1011RowSum, List.map_map,
      Function.comp_def, one_mul]
    rw [ha]
    intro b h; subst b; exact hca

theorem structured_p_subset_row {U : List Nat} {A B P : Finset Nat}
    (hPA : P ⊆ A) {d : Nat × Nat × List Nat × Nat}
    (hd : d ∈ erdos1011ModelDataOfU U) :
    (⟨[(d.1, (-1 : Int)), (2*U.length+d.1, 1)], none, some 0⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    true_and, Option.mem_some_iff, erdos1011RowSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, neg_mul, one_mul, add_zero]
  rw [structuredIndVal_a hj, structuredIndVal_p hj, hm]
  intro b hb; subst b
  by_cases hp : d.2.1 ∈ P
  · simp [hp, hPA hp]
  · by_cases ha : d.2.1 ∈ A <;> simp [hp, ha]

#print axioms structured_dc_rows
#print axioms structured_p_subset_row

#print axioms modelDataAux_mem_inter
#print axioms structured_inter_sum
#print axioms structured_a_inter_sum
#print axioms structured_b_inter_sum
#print axioms structured_p_inter_sum
end ProofLab.Erdos1011N41
