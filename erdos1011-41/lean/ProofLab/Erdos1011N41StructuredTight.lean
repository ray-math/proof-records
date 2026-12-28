import ProofLab.Erdos1011N41StructuredCoverage

namespace ProofLab.Erdos1011N41

theorem structured_dominate_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U)
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataOfU U)
    (hdom : d.2.1 ∈ B → (erdos1011Weight16 d.2.1 : Int) ≤
      ∑ J ∈ P, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) :
    (⟨(U.length+d.1, -(d.2.2.2 : Int)) ::
        d.2.2.1.map (fun i => (2*U.length+i, (1 : Int))), some 0, none⟩ : Erdos1011Row).Satisfies
        (structuredIndVal U A B P) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  have hi := modelDataAux_mem_inter hd
  have hw := modelDataAux_mem_weight hd
  have hp := structured_p_inter_sum (A := A) (B := B) hU hP d.2.1
  rw [← hi] at hp
  have hz : 0 ≤ ∑ J ∈ P, (if d.2.1 &&& J != 0 then (1 : Int) else 0) :=
    Finset.sum_nonneg (fun J hJ => by split <;> omega)
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    and_true, Option.mem_some_iff, erdos1011RowSum, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, one_mul, neg_mul]
  rw [hp, hw, structuredIndVal_b hj, hm]
  intro b hb; subst b
  split <;> rename_i he
  · have h := hdom he
    simp only [mul_one]; omega
  · simp only [mul_zero, neg_zero]; omega

theorem structured_B_fixed_rows {U : List Nat}
    {A B P : Finset Nat} {d : Nat × Nat × List Nat × Nat}
    (hd : d ∈ erdos1011ModelDataOfU U) :
    (d.2.1 ∈ B → (⟨[(U.length+d.1, (1 : Int))], some 1, some 1⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P)) ∧
    (d.2.1 ∉ B → (⟨[(U.length+d.1, (1 : Int))], some 0, some 0⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P)) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  constructor <;> intro h <;>
    simp [Erdos1011Row.Satisfies, erdos1011RowSum, structuredIndVal_b hj, hm, h]

theorem structured_exact_hits_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U)
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataOfU U)
    (exc : Nat)
    (heq : (∑ J ∈ P, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) =
      (erdos1011Weight16 d.2.1 + exc : Int)) :
    (⟨d.2.2.1.map (fun i => (2*U.length+i, (1 : Int))),
        some (d.2.2.2+exc : Nat), some (d.2.2.2+exc : Nat)⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  have hi := modelDataAux_mem_inter hd
  have hw := modelDataAux_mem_weight hd
  have hp := structured_p_inter_sum (A := A) (B := B) hU hP d.2.1
  rw [← hi] at hp
  simp only [Erdos1011Row.Satisfies, Option.mem_some_iff, erdos1011RowSum,
    List.map_map, Function.comp_def, one_mul]
  rw [hp, hw, heq]
  constructor <;> intro b hb <;> subst b <;> push_cast <;> omega

theorem structured_zero_excess_tight_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hP : ∀ I ∈ P, I ∈ U)
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataOfU U)
    (M : Int)
    (htight : d.2.1 ∈ B → (∑ J ∈ P, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) ≤
      erdos1011Weight16 d.2.1)
    (hbig : (∑ J ∈ P, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) ≤
      (erdos1011Weight16 d.2.1 : Int) + M) :
    (⟨(U.length+d.1, M) :: d.2.2.1.map (fun i => (2*U.length+i, (1 : Int))),
      none, some ((d.2.2.2 : Int) + M)⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  have hi := modelDataAux_mem_inter hd
  have hw := modelDataAux_mem_weight hd
  have hp := structured_p_inter_sum (A := A) (B := B) hU hP d.2.1
  rw [← hi] at hp
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
    true_and, Option.mem_some_iff, erdos1011RowSum, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, one_mul]
  rw [hp, hw, structuredIndVal_b hj, hm]
  intro b hb; subst b
  split <;> rename_i he
  · have h := htight he
    simp only [mul_one]; omega
  · simp only [mul_zero]; omega

theorem structured_equality_row {U : List Nat} (hU : U.Nodup)
    {A B P : Finset Nat} (hB : ∀ I ∈ B, I ∈ U)
    {d : Nat × Nat × List Nat × Nat} (hd : d ∈ erdos1011ModelDataOfU U)
    (M : Int)
    (hPA : P ⊆ A)
    (heq : d.2.1 ∈ A → d.2.1 ∉ P →
      (∑ J ∈ B, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) ≤ erdos1011Weight16 d.2.1)
    (hbig : (∑ J ∈ B, (if d.2.1 &&& J != 0 then (1 : Int) else 0)) ≤ M) :
    (⟨(d.1, M-d.2.2.2) :: d.2.2.1.map (fun j => (U.length+j, (1 : Int))) ++
      [(2*U.length+d.1, -M)], none, some M⟩ : Erdos1011Row).Satisfies
      (structuredIndVal U A B P) := by
  obtain ⟨hj, hm⟩ := modelData_mem_index hd
  have hi := modelDataAux_mem_inter hd
  have hw := modelDataAux_mem_weight hd
  have hbs := structured_b_inter_sum (A := A) (P := P) hU hB d.2.1
  rw [← hi] at hbs
  simp only [Erdos1011Row.Satisfies, Option.not_mem_none, false_implies, implies_true,
      true_and, Option.mem_some_iff, erdos1011RowSum, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, one_mul]
  rw [hbs, hw, structuredIndVal_a hj, structuredIndVal_p hj, hm]
  intro b hb; subst b
  by_cases hp : d.2.1 ∈ P
  · have ha := hPA hp
    simp only [ite_eq_left ha, ite_eq_left hp, mul_one]
    omega
  · by_cases ha : d.2.1 ∈ A
    · have h := heq ha hp
      simp only [ite_eq_left ha, ite_eq_right hp, mul_one, mul_zero, add_zero]
      omega
    · simp only [ite_eq_right ha, ite_eq_right hp, mul_zero, add_zero, zero_add]
      omega

#print axioms structured_dominate_row
#print axioms structured_B_fixed_rows
#print axioms structured_exact_hits_row
#print axioms structured_zero_excess_tight_row
#print axioms structured_equality_row
end ProofLab.Erdos1011N41
