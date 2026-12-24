import ProofLab.Erdos1011Universe

/- Erdős #1011, universe 완전성 검사 구간 분할 보조정리 (2026-12-21).
큰 배치의 `decide +kernel`이 메모리 부족(OOM)으로 실패해, 검사 구간을
작은 조각으로 나눠 각각 decide하고 이 보조정리로 합친다. -/

/-- 검사 구간을 두 조각으로 나눠 합친다. -/
theorem erdos1011_checkUnivRange_append {U codes : List Nat}
    {prices : Nat → Nat → Nat × Nat} {s q : Nat}
    {classes bad : List (Nat × Nat)} {lo a b : Nat}
    (h1 : erdos1011CheckUnivRange U codes prices s q classes bad
      lo a = true)
    (h2 : erdos1011CheckUnivRange U codes prices s q classes bad
      (lo + a) b = true) :
    erdos1011CheckUnivRange U codes prices s q classes bad
      lo (a + b) = true := by
  unfold erdos1011CheckUnivRange at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_map, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp h2 i hi
  simpa only [Function.comp_apply, show lo + (a + i) = lo + a + i by omega]
    using h

#print axioms erdos1011_checkUnivRange_append

/-- hit 마스크 검사 구간 분할. -/
theorem erdos1011_checkHitMaskRange_append
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q k lo a b : Nat} {P : List (Nat × Nat)}
    (h1 : erdos1011CheckHitMaskRange data s q P k lo a = true)
    (h2 : erdos1011CheckHitMaskRange data s q P k (lo + a) b = true) :
    erdos1011CheckHitMaskRange data s q P k lo (a + b) = true := by
  unfold erdos1011CheckHitMaskRange at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_map, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp h2 i hi
  simpa only [Function.comp_apply, show lo + (a + i) = lo + a + i by omega]
    using h

/-- hit 마스크(삼각형 조건) 검사 구간 분할. -/
theorem erdos1011_checkHitMaskTriRange_append
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q k lo a b : Nat} {P : List (Nat × Nat)} {good : Nat → Bool}
    (h1 : erdos1011CheckHitMaskTriRange data s q P good k lo a = true)
    (h2 : erdos1011CheckHitMaskTriRange data s q P good k
      (lo + a) b = true) :
    erdos1011CheckHitMaskTriRange data s q P good k lo (a + b) =
      true := by
  unfold erdos1011CheckHitMaskTriRange at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_map, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp h2 i hi
  simpa only [Function.comp_apply, show lo + (a + i) = lo + a + i by omega]
    using h

/-- 배정 검사 구간 분할. -/
theorem erdos1011_checkAssignRange_append
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q ell extCount threshold lo a b : Nat} {opts : List Nat}
    (h1 : erdos1011CheckAssignRange data s q opts ell extCount
      threshold lo a = true)
    (h2 : erdos1011CheckAssignRange data s q opts ell extCount
      threshold (lo + a) b = true) :
    erdos1011CheckAssignRange data s q opts ell extCount threshold
      lo (a + b) = true := by
  unfold erdos1011CheckAssignRange at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_map, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp h2 i hi
  simpa only [Function.comp_apply, show lo + (a + i) = lo + a + i by omega]
    using h

/-- 배정(서로소 조건) 검사 구간 분할. -/
theorem erdos1011_checkAssignDisjointRange_append
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q ell extCount threshold lo a b : Nat} {opts : List Nat}
    (h1 : erdos1011CheckAssignDisjointRange data s q opts ell
      extCount threshold lo a = true)
    (h2 : erdos1011CheckAssignDisjointRange data s q opts ell
      extCount threshold (lo + a) b = true) :
    erdos1011CheckAssignDisjointRange data s q opts ell extCount
      threshold lo (a + b) = true := by
  unfold erdos1011CheckAssignDisjointRange at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_map, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp h2 i hi
  simpa only [Function.comp_apply, show lo + (a + i) = lo + a + i by omega]
    using h
