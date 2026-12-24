import ProofLab.Erdos1011Branches4544
import ProofLab.Erdos1011U10L7Q58Complete
import ProofLab.Erdos1011U10L5Q62Complete
import ProofLab.Erdos1011U10L5Q57Complete
import ProofLab.Erdos1011U10L7Q58Common
import ProofLab.Erdos1011U10L5Q62Common
import ProofLab.Erdos1011U10L5Q57Common

/- Erdős #1011, n=44 s=10 세 하위경우 discharge (2026-12-20).

`Erdos1011TenHard44`의 세 경우:
- ℓ=7, 외곽 무간선, e=19: 교차 간선 ≥9, 배정 hit q=58.
- ℓ=5, 외곽 무간선, e=15: 교차 간선 ≥10, 배정 hit q=62.
- ℓ=5, cap≤5, e=20: (작업 중)
-/

open SimpleGraph

/-- 간선 수 분해: 2e ≤ 사이클 내부 bound + 2·교차 + 2·외곽. -/
theorem erdos1011_two_edges_le_cross {s ell k : Nat}
    (hell : 2 ≤ ell) (hells : ell ≤ s)
    (K : SimpleGraph (Fin s)) [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (outside : Erdos1011.adjPairCount K
      (Erdos1011.Extension.cycleVertices hells)ᶜ
      (Erdos1011.Extension.cycleVertices hells)ᶜ ≤ 2 * k) :
    2 * K.edgeFinset.card ≤ ell * (ell / 2) +
      2 * Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices hells)ᶜ
        (Erdos1011.Extension.cycleVertices hells) + 2 * k := by
  classical
  let C := Erdos1011.Extension.cycleVertices hells
  let B := Cᶜ
  have cardC : C.card = ell := by
    simp [C, Erdos1011.Extension.cycleVertices]
  have per (x : Fin s) :
      (∑ y ∈ C, if K.Adj x y then 1 else 0) ≤ ell / 2 := by
    have h := Erdos1011.Extension.cycle_intersection_card_le
      hell hells K hcyc (K.neighborFinset x) (by
        simpa only [coe_neighborFinset] using
          K.isIndepSet_neighborSet_of_triangleFree htri x)
    have eq : C.filter (K.Adj x) = K.neighborFinset x ∩ C := by
      ext y
      simp [and_comm]
    rwa [← Finset.card_filter, eq]
  have inside : Erdos1011.adjPairCount K C C ≤ ell * (ell / 2) := by
    have h := Finset.sum_le_sum (s := C) (fun x _ => per x)
    have h2 : (∑ _i ∈ C, ell / 2) = ell * (ell / 2) := by
      rw [Finset.sum_const, cardC, smul_eq_mul]
    rw [h2] at h
    simpa [Erdos1011.adjPairCount] using h
  have d : Disjoint C B := disjoint_compl_right
  have part : C ∪ B = Finset.univ := Finset.union_compl _
  have total := Erdos1011.vertexDegree_sum_eq_twice_edgeCount K
  rw [Erdos1011.sum_vertexDegree_eq_adjPairCount_univ K,
    Erdos1011.edgeCount_eq_edgeFinset_card_r4 K,
    ← part, Erdos1011.adjPairCount_right_union K _ _ _ d,
    Erdos1011.adjPairCount_symm K (C ∪ B) C,
    Erdos1011.adjPairCount_right_union K _ _ _ d,
    Erdos1011.adjPairCount_symm K (C ∪ B) B,
    Erdos1011.adjPairCount_right_union K _ _ _ d,
    Erdos1011.adjPairCount_symm K C B] at total
  have hBC : Erdos1011.adjPairCount K B C =
      Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices hells)ᶜ
        (Erdos1011.Extension.cycleVertices hells) := rfl
  have hBB : Erdos1011.adjPairCount K B B =
      Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices hells)ᶜ
        (Erdos1011.Extension.cycleVertices hells)ᶜ := rfl
  omega

/-- s=10, ℓ=7, q=58 universe 인증서. -/
theorem erdos1011_surplus_le_U10L7Q58
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L7Q58 10 58 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 58 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L7Q58_eq]; rfl)
    erdos1011_univU10L7Q58_nodup_check
    erdos1011_univU10L7Q58_alpha_check
    erdos1011_binomU10L7Q58
    erdos1011_badDataU10L7Q58_eq
    (fun r j hr hj hjr => erdos1011_completeU10L7Q58 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit

/-- s=10, ℓ=5, q=62 universe 인증서. -/
theorem erdos1011_surplus_le_U10L5Q62
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5Q62 10 62 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 62 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L5Q62_eq]; rfl)
    erdos1011_univU10L5Q62_nodup_check
    erdos1011_univU10L5Q62_alpha_check
    erdos1011_binomU10L5Q62
    erdos1011_badDataU10L5Q62_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5Q62 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit

/-- 외곽 정점 x의 C5 이웃 마스크는 허용 목록에 있고,
비트와 가중치가 인접 여부와 일치한다. -/
theorem erdos1011_mask5_spec {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K) (x : Fin 10) :
    ∃ m ∈ erdos1011OptsU10L5Q62,
      (∀ v : Nat, ∀ _hv : v < 5, m.testBit v =
        decide (K.Adj ⟨v, by omega⟩ x)) ∧
      erdos1011Weight16 m =
        ∑ v ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10)),
          if K.Adj x v then 1 else 0 := by
  classical
  have hc01 : K.Adj 0 1 := hcyc (by decide)
  have hc12 : K.Adj 1 2 := hcyc (by decide)
  have hc23 : K.Adj 2 3 := hcyc (by decide)
  have hc34 : K.Adj 3 4 := hcyc (by decide)
  have hc40 : K.Adj 4 0 := hcyc (by decide)
  have key : ∀ b0 b1 b2 b3 b4 : Bool,
      (b0 && b1) = false → (b1 && b2) = false → (b2 && b3) = false →
      (b3 && b4) = false → (b4 && b0) = false →
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat) ∈ erdos1011OptsU10L5Q62 ∧
      erdos1011Weight16 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat +
        8 * b3.toNat + 16 * b4.toNat) =
        b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat ∧
      ∀ v : Nat, ∀ _hv : v < 5,
        (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
          16 * b4.toNat).testBit v =
          [b0, b1, b2, b3, b4].getD v false := by
    decide
  have h01 : ¬(K.Adj 0 x ∧ K.Adj 1 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc01, h.1, h.2⟩)
  have h12 : ¬(K.Adj 1 x ∧ K.Adj 2 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc12, h.1, h.2⟩)
  have h23 : ¬(K.Adj 2 x ∧ K.Adj 3 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc23, h.1, h.2⟩)
  have h34 : ¬(K.Adj 3 x ∧ K.Adj 4 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc34, h.1, h.2⟩)
  have h40 : ¬(K.Adj 4 x ∧ K.Adj 0 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc40, h.1, h.2⟩)
  obtain ⟨hmem, hweight, hbits⟩ := key (decide (K.Adj 0 x))
    (decide (K.Adj 1 x)) (decide (K.Adj 2 x)) (decide (K.Adj 3 x))
    (decide (K.Adj 4 x)) (by simp; tauto) (by simp; tauto) (by simp; tauto)
    (by simp; tauto) (by simp; tauto)
  refine ⟨_, hmem, ?_, ?_⟩
  · intro v hv
    rw [hbits v hv]
    interval_cases v <;> simp
  · rw [hweight]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have htoNat : ∀ p : Prop, ∀ [Decidable p],
        (decide p).toNat = if p then 1 else 0 := by
      intro p _
      by_cases h : p <;> simp [h]
    simp only [htoNat, K.adj_comm x]
    omega

theorem erdos1011_mask7_spec {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K) (x : Fin 10) :
    ∃ m ∈ erdos1011OptsU10L7Q58,
      (∀ v : Nat, ∀ _hv : v < 7, m.testBit v =
        decide (K.Adj ⟨v, by omega⟩ x)) ∧
      erdos1011Weight16 m =
        ∑ v ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)),
          if K.Adj x v then 1 else 0 := by
  classical
  have hc01 : K.Adj 0 1 := hcyc (by decide)
  have hc12 : K.Adj 1 2 := hcyc (by decide)
  have hc23 : K.Adj 2 3 := hcyc (by decide)
  have hc34 : K.Adj 3 4 := hcyc (by decide)
  have hc45 : K.Adj 4 5 := hcyc (by decide)
  have hc56 : K.Adj 5 6 := hcyc (by decide)
  have hc60 : K.Adj 6 0 := hcyc (by decide)
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      (b0 && b1) = false → (b1 && b2) = false → (b2 && b3) = false →
      (b3 && b4) = false → (b4 && b5) = false → (b5 && b6) = false →
      (b6 && b0) = false →
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat) ∈
        erdos1011OptsU10L7Q58 ∧
      erdos1011Weight16 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat +
        8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat) =
        b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat +
          b5.toNat + b6.toNat ∧
      ∀ v : Nat, ∀ _hv : v < 7,
        (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
          16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat).testBit v =
          [b0, b1, b2, b3, b4, b5, b6].getD v false := by
    decide
  have h01 : ¬(K.Adj 0 x ∧ K.Adj 1 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc01, h.1, h.2⟩)
  have h12 : ¬(K.Adj 1 x ∧ K.Adj 2 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc12, h.1, h.2⟩)
  have h23 : ¬(K.Adj 2 x ∧ K.Adj 3 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc23, h.1, h.2⟩)
  have h34 : ¬(K.Adj 3 x ∧ K.Adj 4 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc34, h.1, h.2⟩)
  have h45 : ¬(K.Adj 4 x ∧ K.Adj 5 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc45, h.1, h.2⟩)
  have h56 : ¬(K.Adj 5 x ∧ K.Adj 6 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc56, h.1, h.2⟩)
  have h60 : ¬(K.Adj 6 x ∧ K.Adj 0 x) := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hc60, h.1, h.2⟩)
  obtain ⟨hmem, hweight, hbits⟩ := key (decide (K.Adj 0 x))
    (decide (K.Adj 1 x)) (decide (K.Adj 2 x)) (decide (K.Adj 3 x))
    (decide (K.Adj 4 x)) (decide (K.Adj 5 x)) (decide (K.Adj 6 x))
    (by simp; tauto) (by simp; tauto) (by simp; tauto) (by simp; tauto)
    (by simp; tauto) (by simp; tauto) (by simp; tauto)
  refine ⟨_, hmem, ?_, ?_⟩
  · intro v hv
    rw [hbits v hv]
    interval_cases v <;> simp
  · rw [hweight]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have htoNat : ∀ p : Prop, ∀ [Decidable p],
        (decide p).toNat = if p then 1 else 0 := by
      intro p _
      by_cases h : p <;> simp [h]
    simp only [htoNat, K.adj_comm x]
    omega

/-- 배정 간선은 실제로 K에 있다 (마스크 비트가 인접을 뜻할 때). -/
theorem erdos1011_adj_of_mem_assignEdges {opts : List Nat}
    {ell extCount code : Nat} {K : SimpleGraph (Fin 10)}
    (hsum : ell + extCount = 10)
    (hmask : ∀ t, ∀ _ht : t < extCount, ∀ v, ∀ _hv : v < ell,
      (erdos1011AssignMask opts code t).testBit v = true →
      K.Adj ⟨v, by omega⟩ ⟨ell + t, by omega⟩) :
    ∀ p ∈ erdos1011AssignEdges opts ell extCount code,
      ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
        K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  intro p hp h1 h2
  unfold erdos1011AssignEdges at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨t, ht, hp⟩ := hp
  rw [List.mem_range] at ht
  rw [List.mem_filterMap] at hp
  obtain ⟨v, hv, hp⟩ := hp
  rw [List.mem_range] at hv
  by_cases htest : (erdos1011AssignMask opts code t).testBit v = true
  · rw [ite_eq_left htest] at hp
    have hadj := hmask t ht v hv htest
    have hpp : p = (v, ell + t) := by
      injection hp with h
      exact h.symm
    subst hpp
    exact hadj
  · rw [ite_eq_right htest] at hp
    simp at hp

/-- 허용 마스크끼리 비트가 겹치지 않으면 AND가 0이다. -/
theorem erdos1011_mask_and_eq_zero {a b : Nat}
    (ha : a ∈ erdos1011OptsU10L5Q62)
    (hb : b ∈ erdos1011OptsU10L5Q62)
    (h : ∀ v : Nat, v < 5 → ¬(a.testBit v ∧ b.testBit v)) :
    a &&& b = 0 := by
  have hdec : ∀ a ∈ erdos1011OptsU10L5Q62,
      ∀ b ∈ erdos1011OptsU10L5Q62,
        (∀ v : Nat, v < 5 → ¬(a.testBit v ∧ b.testBit v)) →
        a &&& b = 0 := by decide
  exact hdec a ha b hb h

/-- ℓ=5: K의 교차 간선 배정 코드가 존재한다. -/
theorem erdos1011_assign5_code {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K) :
    ∃ code < 11 ^ 5,
      (∀ p ∈ erdos1011AssignEdges erdos1011OptsU10L5Q62 5 5 code,
        ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
          K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩) ∧
      erdos1011AssignWeight erdos1011OptsU10L5Q62 5 code =
        Erdos1011.adjPairCount K
          (Erdos1011.Extension.cycleVertices
            (show 5 ≤ 10 by norm_num))ᶜ
          (Erdos1011.Extension.cycleVertices
            (show 5 ≤ 10 by norm_num)) ∧
      erdos1011AssignWeight erdos1011OptsU10L5Q62 5 code ≤ 10 ∧
      ((∃ x y : Fin 10, 5 ≤ x.val ∧ x.val < y.val ∧ K.Adj x y) →
        erdos1011AssignHasDisjoint erdos1011OptsU10L5Q62 5 code =
          true) := by
  classical
  obtain ⟨m5, hm5, hbit5, hw5⟩ := erdos1011_mask5_spec htri hcyc 5
  obtain ⟨m6, hm6, hbit6, hw6⟩ := erdos1011_mask5_spec htri hcyc 6
  obtain ⟨m7, hm7, hbit7, hw7⟩ := erdos1011_mask5_spec htri hcyc 7
  obtain ⟨m8, hm8, hbit8, hw8⟩ := erdos1011_mask5_spec htri hcyc 8
  obtain ⟨m9, hm9, hbit9, hw9⟩ := erdos1011_mask5_spec htri hcyc 9
  set i5 := erdos1011OptsU10L5Q62.idxOf m5 with hi5_def
  set i6 := erdos1011OptsU10L5Q62.idxOf m6 with hi6_def
  set i7 := erdos1011OptsU10L5Q62.idxOf m7 with hi7_def
  set i8 := erdos1011OptsU10L5Q62.idxOf m8 with hi8_def
  set i9 := erdos1011OptsU10L5Q62.idxOf m9 with hi9_def
  have hi5 : i5 < 11 := List.idxOf_lt_length_iff.mpr hm5
  have hi6 : i6 < 11 := List.idxOf_lt_length_iff.mpr hm6
  have hi7 : i7 < 11 := List.idxOf_lt_length_iff.mpr hm7
  have hi8 : i8 < 11 := List.idxOf_lt_length_iff.mpr hm8
  have hi9 : i9 < 11 := List.idxOf_lt_length_iff.mpr hm9
  have hlen : erdos1011OptsU10L5Q62.length = 11 := rfl
  have hmask0 : erdos1011AssignMask erdos1011OptsU10L5Q62
      (i5 + 11 * i6 + 121 * i7 + 1331 * i8 + 14641 * i9) 0 = m5 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i5 + 11 * i6 + 121 * i7 + 1331 * i8 +
        14641 * i9) / 11 ^ 0 % 11 = i5 by omega]
    simp [hi5_def, List.getElem?_idxOf hm5]
  have hmask1 : erdos1011AssignMask erdos1011OptsU10L5Q62
      (i5 + 11 * i6 + 121 * i7 + 1331 * i8 + 14641 * i9) 1 = m6 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i5 + 11 * i6 + 121 * i7 + 1331 * i8 +
        14641 * i9) / 11 ^ 1 % 11 = i6 by omega]
    simp [hi6_def, List.getElem?_idxOf hm6]
  have hmask2 : erdos1011AssignMask erdos1011OptsU10L5Q62
      (i5 + 11 * i6 + 121 * i7 + 1331 * i8 + 14641 * i9) 2 = m7 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i5 + 11 * i6 + 121 * i7 + 1331 * i8 +
        14641 * i9) / 11 ^ 2 % 11 = i7 by omega]
    simp [hi7_def, List.getElem?_idxOf hm7]
  have hmask3 : erdos1011AssignMask erdos1011OptsU10L5Q62
      (i5 + 11 * i6 + 121 * i7 + 1331 * i8 + 14641 * i9) 3 = m8 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i5 + 11 * i6 + 121 * i7 + 1331 * i8 +
        14641 * i9) / 11 ^ 3 % 11 = i8 by omega]
    simp [hi8_def, List.getElem?_idxOf hm8]
  have hmask4 : erdos1011AssignMask erdos1011OptsU10L5Q62
      (i5 + 11 * i6 + 121 * i7 + 1331 * i8 + 14641 * i9) 4 = m9 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i5 + 11 * i6 + 121 * i7 + 1331 * i8 +
        14641 * i9) / 11 ^ 4 % 11 = i9 by omega]
    simp [hi9_def, List.getElem?_idxOf hm9]
  refine ⟨i5 + 11 * i6 + 121 * i7 + 1331 * i8 + 14641 * i9,
    by omega, ?_, ?_, ?_, ?_⟩
  · apply erdos1011_adj_of_mem_assignEdges (by norm_num)
    intro t ht v hv htest
    interval_cases t
    · rw [hmask0, hbit5 v hv] at htest
      exact of_decide_eq_true htest
    · rw [hmask1, hbit6 v hv] at htest
      exact of_decide_eq_true htest
    · rw [hmask2, hbit7 v hv] at htest
      exact of_decide_eq_true htest
    · rw [hmask3, hbit8 v hv] at htest
      exact of_decide_eq_true htest
    · rw [hmask4, hbit9 v hv] at htest
      exact of_decide_eq_true htest
  · have hC : Erdos1011.Extension.cycleVertices
        (show 5 ≤ 10 by norm_num) =
        ({0, 1, 2, 3, 4} : Finset (Fin 10)) := by
      ext x
      fin_cases x <;> decide
    have hB : (Erdos1011.Extension.cycleVertices
        (show 5 ≤ 10 by norm_num))ᶜ =
        ({5, 6, 7, 8, 9} : Finset (Fin 10)) := by
      rw [hC]
      ext x
      fin_cases x <;> decide
    rw [hB, hC]
    unfold erdos1011AssignWeight Erdos1011.adjPairCount
    simp only [List.range_succ, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.map_append, List.sum_append,
      List.range_zero, hmask0, hmask1, hmask2, hmask3,
      hmask4, hw5, hw6, hw7, hw8, hw9]
    conv_rhs => rw [
      Finset.sum_insert (s := ({6, 7, 8, 9} : Finset (Fin 10)))
        (by decide),
      Finset.sum_insert (s := ({7, 8, 9} : Finset (Fin 10)))
        (by decide),
      Finset.sum_insert (s := ({8, 9} : Finset (Fin 10))) (by decide),
      Finset.sum_insert (s := ({9} : Finset (Fin 10))) (by decide),
      Finset.sum_singleton]
    omega
  · have hle : ∀ m ∈ erdos1011OptsU10L5Q62,
        erdos1011Weight16 m ≤ 2 := by decide
    unfold erdos1011AssignWeight
    simp only [List.range_succ, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.map_append, List.sum_append,
      List.range_zero, hmask0, hmask1, hmask2, hmask3,
      hmask4]
    have h5 := hle m5 hm5
    have h6 := hle m6 hm6
    have h7 := hle m7 hm7
    have h8 := hle m8 hm8
    have h9 := hle m9 hm9
    omega
  · have hdisj : ∀ {x y : Fin 10} {mx my : Nat},
        mx ∈ erdos1011OptsU10L5Q62 →
        my ∈ erdos1011OptsU10L5Q62 →
        (∀ v : Nat, ∀ _hv : v < 5, mx.testBit v =
          decide (K.Adj ⟨v, by omega⟩ x)) →
        (∀ v : Nat, ∀ _hv : v < 5, my.testBit v =
          decide (K.Adj ⟨v, by omega⟩ y)) →
        K.Adj x y → mx &&& my = 0 := by
      intro x y mx my hmx hmy hbitx hbity hadj
      apply erdos1011_mask_and_eq_zero hmx hmy
      intro v hv hboth
      rw [hbitx v hv, hbity v hv] at hboth
      exact htri _ (is3Clique_triple_iff.mpr
        ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2, hadj⟩)
    rintro ⟨x, y, hx, hxy, hadj⟩
    unfold erdos1011AssignHasDisjoint
    simp only [List.any_eq_true, List.mem_range]
    fin_cases x <;> fin_cases y <;> simp_all only [] <;>
      first
        | omega
        | exact ⟨0, by norm_num, 1, by norm_num, by
            simp [hmask0, hmask1]; exact hdisj hm5 hm6 hbit5 hbit6 hadj⟩
        | exact ⟨0, by norm_num, 2, by norm_num, by
            simp [hmask0, hmask2]; exact hdisj hm5 hm7 hbit5 hbit7 hadj⟩
        | exact ⟨0, by norm_num, 3, by norm_num, by
            simp [hmask0, hmask3]; exact hdisj hm5 hm8 hbit5 hbit8 hadj⟩
        | exact ⟨0, by norm_num, 4, by norm_num, by
            simp [hmask0, hmask4]; exact hdisj hm5 hm9 hbit5 hbit9 hadj⟩
        | exact ⟨1, by norm_num, 2, by norm_num, by
            simp [hmask1, hmask2]; exact hdisj hm6 hm7 hbit6 hbit7 hadj⟩
        | exact ⟨1, by norm_num, 3, by norm_num, by
            simp [hmask1, hmask3]; exact hdisj hm6 hm8 hbit6 hbit8 hadj⟩
        | exact ⟨1, by norm_num, 4, by norm_num, by
            simp [hmask1, hmask4]; exact hdisj hm6 hm9 hbit6 hbit9 hadj⟩
        | exact ⟨2, by norm_num, 3, by norm_num, by
            simp [hmask2, hmask3]; exact hdisj hm7 hm8 hbit7 hbit8 hadj⟩
        | exact ⟨2, by norm_num, 4, by norm_num, by
            simp [hmask2, hmask4]; exact hdisj hm7 hm9 hbit7 hbit9 hadj⟩
        | exact ⟨3, by norm_num, 4, by norm_num, by
            simp [hmask3, hmask4]; exact hdisj hm8 hm9 hbit8 hbit9 hadj⟩

/-- ℓ=7: K의 교차 간선 배정 코드가 존재한다. -/
theorem erdos1011_assign7_code {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K) :
    ∃ code < 29 ^ 3,
      (∀ p ∈ erdos1011AssignEdges erdos1011OptsU10L7Q58 7 3 code,
        ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
          K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩) ∧
      erdos1011AssignWeight erdos1011OptsU10L7Q58 3 code =
        Erdos1011.adjPairCount K
          (Erdos1011.Extension.cycleVertices
            (show 7 ≤ 10 by norm_num))ᶜ
          (Erdos1011.Extension.cycleVertices
            (show 7 ≤ 10 by norm_num)) := by
  classical
  obtain ⟨m7, hm7, hbit7, hw7⟩ := erdos1011_mask7_spec htri hcyc 7
  obtain ⟨m8, hm8, hbit8, hw8⟩ := erdos1011_mask7_spec htri hcyc 8
  obtain ⟨m9, hm9, hbit9, hw9⟩ := erdos1011_mask7_spec htri hcyc 9
  set i7 := erdos1011OptsU10L7Q58.idxOf m7 with hi7_def
  set i8 := erdos1011OptsU10L7Q58.idxOf m8 with hi8_def
  set i9 := erdos1011OptsU10L7Q58.idxOf m9 with hi9_def
  have hi7 : i7 < 29 := List.idxOf_lt_length_iff.mpr hm7
  have hi8 : i8 < 29 := List.idxOf_lt_length_iff.mpr hm8
  have hi9 : i9 < 29 := List.idxOf_lt_length_iff.mpr hm9
  have hlen : erdos1011OptsU10L7Q58.length = 29 := rfl
  have hmask0 : erdos1011AssignMask erdos1011OptsU10L7Q58
      (i7 + 29 * i8 + 841 * i9) 0 = m7 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i7 + 29 * i8 + 841 * i9) / 29 ^ 0 % 29 = i7 by
      omega]
    simp [hi7_def, List.getElem?_idxOf hm7]
  have hmask1 : erdos1011AssignMask erdos1011OptsU10L7Q58
      (i7 + 29 * i8 + 841 * i9) 1 = m8 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i7 + 29 * i8 + 841 * i9) / 29 ^ 1 % 29 = i8 by
      omega]
    simp [hi8_def, List.getElem?_idxOf hm8]
  have hmask2 : erdos1011AssignMask erdos1011OptsU10L7Q58
      (i7 + 29 * i8 + 841 * i9) 2 = m9 := by
    unfold erdos1011AssignMask
    rw [hlen, show (i7 + 29 * i8 + 841 * i9) / 29 ^ 2 % 29 = i9 by
      omega]
    simp [hi9_def, List.getElem?_idxOf hm9]
  refine ⟨i7 + 29 * i8 + 841 * i9, by omega, ?_, ?_⟩
  · apply erdos1011_adj_of_mem_assignEdges (by norm_num)
    intro t ht v hv htest
    interval_cases t
    · rw [hmask0, hbit7 v hv] at htest
      exact of_decide_eq_true htest
    · rw [hmask1, hbit8 v hv] at htest
      exact of_decide_eq_true htest
    · rw [hmask2, hbit9 v hv] at htest
      exact of_decide_eq_true htest
  · have hC : Erdos1011.Extension.cycleVertices
        (show 7 ≤ 10 by norm_num) =
        ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) := by
      ext x
      fin_cases x <;> decide
    have hB : (Erdos1011.Extension.cycleVertices
        (show 7 ≤ 10 by norm_num))ᶜ =
        ({7, 8, 9} : Finset (Fin 10)) := by
      rw [hC]
      ext x
      fin_cases x <;> decide
    rw [hB, hC]
    unfold erdos1011AssignWeight Erdos1011.adjPairCount
    simp only [List.range_succ, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.map_append, List.sum_append,
      List.range_zero, hmask0, hmask1, hmask2, hw7, hw8, hw9]
    conv_rhs => rw [
      Finset.sum_insert (s := ({8, 9} : Finset (Fin 10))) (by decide),
      Finset.sum_insert (s := ({9} : Finset (Fin 10))) (by decide),
      Finset.sum_singleton]
    omega

/-- 외곽 무간선이면 외곽 순서쌍 수는 0이다. -/
theorem erdos1011_adjPairCount_compl_eq_zero {ell : Nat}
    (hells : ell ≤ 10) {K : SimpleGraph (Fin 10)}
    [DecidableRel K.Adj]
    (hedgeless : ∀ x y : Fin 10, ell ≤ x.val → x.val < y.val →
      ¬K.Adj x y) :
    Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices hells)ᶜ
        (Erdos1011.Extension.cycleVertices hells)ᶜ = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.mem_compl, erdos1011_mem_cycleVertices_iff] at hx hy
  push_neg at hx hy
  apply ite_eq_right
  intro hadj
  rcases lt_trichotomy x.val y.val with h | h | h
  · exact hedgeless x y hx h hadj
  · exact absurd (Fin.ext h) hadj.ne
  · exact hedgeless y x hy h hadj.symm

/-- 하위경우 1: ℓ=7, 외곽 무간선, e=19이면 surplus≤58. -/
theorem erdos1011_hard44_case1
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 10))}
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K)
    (hedgeless : ∀ x y : Fin 10, 7 ≤ x.val → x.val < y.val →
      ¬K.Adj x y)
    (he : K.edgeFinset.card = 19)
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J) :
    Erdos1011.supportSurplus A B ≤ 58 := by
  classical
  obtain ⟨code, hcode, hedges, hweight⟩ :=
    erdos1011_assign7_code htri hcyc
  have hdecomp := erdos1011_two_edges_le_cross (by norm_num)
    (by norm_num) K htri hcyc (k := 0) (by
      rw [erdos1011_adjPairCount_compl_eq_zero (by norm_num)
        hedgeless])
  rw [he, ← hweight] at hdecomp
  have hcross : 9 ≤ erdos1011AssignWeight erdos1011OptsU10L7Q58
      3 code := by omega
  exact erdos1011_surplus_le_U10L7Q58 hcyc hA hB hcompat hcov hedges
    (erdos1011_hitU10L7Q58_assign hcode hcross)

/-- 하위경우 2: ℓ=5, 외곽 무간선, e=15이면 surplus≤62. -/
theorem erdos1011_hard44_case2
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 10))}
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    (hedgeless : ∀ x y : Fin 10, 5 ≤ x.val → x.val < y.val →
      ¬K.Adj x y)
    (he : K.edgeFinset.card = 15)
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J) :
    Erdos1011.supportSurplus A B ≤ 62 := by
  classical
  obtain ⟨code, hcode, hedges, hweight, -, -⟩ :=
    erdos1011_assign5_code htri hcyc
  have hdecomp := erdos1011_two_edges_le_cross (by norm_num)
    (by norm_num) K htri hcyc (k := 0) (by
      rw [erdos1011_adjPairCount_compl_eq_zero (by norm_num)
        hedgeless])
  rw [he, ← hweight] at hdecomp
  have hcross : 10 ≤ erdos1011AssignWeight erdos1011OptsU10L5Q62
      5 code := by omega
  exact erdos1011_surplus_le_U10L5Q62 hcyc hA hB hcompat hcov hedges
    (erdos1011_hitU10L5Q62_assign hcode hcross)

/-- s=10, ℓ=5, cap≤5, q=57 universe 인증서. -/
theorem erdos1011_surplus_le_U10L5Q57
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 5)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5Q57 10 57 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 57 := by
  classical
  set U := erdos1011UnivU10L5Q57 with hU_def
  have hu : ∀ i ∈ U, i < 1024 := fun i hi =>
    erdos1011_univU10L5Q57_lt hi
  have hα : ∀ i ∈ U, erdos1011Weight16 i ≤ 5 := fun i hi =>
    (of_decide_eq_true
      (erdos1011_all_true erdos1011_univU10L5Q57_alpha_check hi)).1
  have hU0 : ∀ i ∈ U, i ≠ 0 := fun i hi =>
    (of_decide_eq_true
      (erdos1011_all_true erdos1011_univU10L5Q57_alpha_check hi)).2
  have hsub : ∀ {F : Finset (Finset (Fin 10))},
      (∀ I ∈ F, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      (∀ I ∈ F, I.card ≤ 5) →
      F ⊆ erdos1011DecodeFamily 10
        (erdos1011FilterEdges U E).toFinset := by
    intro F hF hcapF I hI
    have hmem : I ∈ erdos1011DecodeFamily 10
        (erdos1011IndepMasks 10
          (erdos1011CycleEdges 5 ++ E)).toFinset := by
      refine erdos1011_subset_decodeFamily_indepMasks ?_ hF hI
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact erdos1011_cycle_adj_of_mem (by norm_num) (by norm_num)
          hcyc p hp
      · exact hE p hp
    obtain ⟨m, hm, hdecode⟩ := Finset.mem_image.mp hmem
    rw [List.mem_toFinset] at hm
    have hm' := erdos1011_mem_indepMasks.mp hm
    refine Finset.mem_image.mpr ⟨m, ?_, hdecode⟩
    rw [List.mem_toFinset, erdos1011FilterEdges, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [hU_def, erdos1011_univU10L5Q57_eq, List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [erdos1011_mem_indepMasks]
        exact ⟨hm'.1, hm'.2.1, fun e he =>
          hm'.2.2 e (List.mem_append_left E he)⟩
      · have hw := erdos1011_weight16_eq_card_decode_10 m
          (by omega)
        rw [hdecode] at hw
        have hcapI := hcapF I hI
        simp only [decide_eq_true_eq]
        omega
    · rw [List.all_eq_true]
      intro p hp
      have hnot := hm'.2.2 p (List.mem_append_right _ hp)
      unfold erdos1011ContainsPair
      cases h1 : m.testBit p.1 <;> cases h2 : m.testBit p.2 <;>
        simp [h1, h2] at hnot ⊢
  apply erdos1011_surplus_le_of_row_cert
    (u := erdos1011FilterEdges U E)
    (List.Sublist.nodup List.filter_sublist
      erdos1011_univU10L5Q57_nodup_check)
    (fun i hi => hu i (List.Sublist.mem hi List.filter_sublist))
    erdos1011_weight16_eq_card_decode_10
    (hsub hA (fun I hI => hcap I (Or.inl hI)))
    (hsub hB (fun I hI => hcap I (Or.inr hI))) hcompat hcov
  intro r j hr hj hjr
  apply erdos1011_row_cert_of_complete_hit
    erdos1011_univU10L5Q57_nodup_check hu
    erdos1011_weight16_eq_card_decode_10 hα hU0
    _ erdos1011_badDataU10L5Q57_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5Q57 hr hj hjr)
    hhit hr hj hjr
  intro rs js hrs hjpos hjs hclass
  exact erdos1011_binomU10L5Q57 ⟨rs, by omega⟩ ⟨js, by omega⟩
    hjpos hjs hclass

/-- 하위경우 3: ℓ=5, cap≤5, e=20이면 surplus≤57. -/
theorem erdos1011_hard44_case3
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 10))}
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    (hcapK : ∀ J : Finset (Fin 10),
      K.IsIndepSet (J : Set (Fin 10)) → J.card ≤ 5)
    (he : K.edgeFinset.card = 20)
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J) :
    Erdos1011.supportSurplus A B ≤ 57 := by
  classical
  have hcap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 5 := by
    intro I hI
    rcases hI with hI | hI
    · exact hcapK I (hA I hI).2
    · exact hcapK I (hB I hI).2
  set mask := erdos1011ExtMaskList K erdos1011ExtPairsU10L5Ext6
    with hmask_def
  have hweight_mask : erdos1011Weight16 mask =
      (erdos1011ExtPairsU10L5Ext6.filter fun p =>
        decide (K.Adj (Fin.ofNat 10 p.1) (Fin.ofNat 10 p.2))).length :=
    erdos1011_weight16_extMaskList (by decide)
  by_cases hext6 : 6 ≤ erdos1011Weight16 mask
  · have hsur := erdos1011_surplus_le_U10L5Ext6 hcyc hA hB hcompat
      hcov
      (E := erdos1011EdgesOfMask erdos1011ExtPairsU10L5Ext6 mask)
      (erdos1011_adj_of_mem_edgesOfMask_extMaskList (by decide))
      (erdos1011_hitU10L5Ext6_mask
        (erdos1011_extMaskList_lt (by decide)) hext6)
    omega
  · push_neg at hext6
    obtain ⟨code, hcode, hedges, hweight, hweight_le, hdisj_of_edge⟩ :=
      erdos1011_assign5_code htri hcyc
    have houtside : Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices
          (show 5 ≤ 10 by norm_num))ᶜ
        (Erdos1011.Extension.cycleVertices
          (show 5 ≤ 10 by norm_num))ᶜ =
        2 * erdos1011Weight16 mask := by
      rw [erdos1011_adjPairCount_ext10_eq, hweight_mask]
      rfl
    have hdecomp := erdos1011_two_edges_le_cross (by norm_num)
      (by norm_num) K htri hcyc (k := erdos1011Weight16 mask)
      (by rw [houtside])
    rw [he, ← hweight] at hdecomp
    have hcross : 10 ≤ erdos1011AssignWeight
        erdos1011OptsU10L5Q62 5 code := by omega
    have hext_pos : 1 ≤ erdos1011Weight16 mask := by omega
    have hex_edge : ∃ x y : Fin 10, 5 ≤ x.val ∧ x.val < y.val ∧
        K.Adj x y := by
      rw [hweight_mask] at hext_pos
      have hne : (erdos1011ExtPairsU10L5Ext6.filter fun p =>
          decide (K.Adj (Fin.ofNat 10 p.1)
            (Fin.ofNat 10 p.2))).length ≠ 0 := by omega
      obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
      rw [List.mem_filter] at hp
      have hadj := of_decide_eq_true hp.2
      have hpairs : p ∈ erdos1011ExtPairsU10L5Ext6 := hp.1
      unfold erdos1011ExtPairsU10L5Ext6 at hpairs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpairs
      rcases hpairs with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        exact ⟨_, _, by norm_num, by norm_num, hadj⟩
    exact erdos1011_surplus_le_U10L5Q57 hcyc hA hB hcap hcompat hcov
      hedges
      (erdos1011_hitU10L5Q57_assign hcode hcross
        (hdisj_of_edge hex_edge))

/-- n=44, s=10 세 하위경우 전부 discharge. -/
theorem erdos1011_tenHard44 : Erdos1011TenHard44 :=
  ⟨fun htri hcyc hedgeless he hA hB hcompat hcov =>
      erdos1011_hard44_case1 htri hcyc hedgeless he hA hB hcompat
        hcov,
    fun htri hcyc hedgeless he hA hB hcompat hcov =>
      erdos1011_hard44_case2 htri hcyc hedgeless he hA hB hcompat
        hcov,
    fun htri hcyc hcap he hA hB hcompat hcov =>
      erdos1011_hard44_case3 htri hcyc hcap he hA hB hcompat hcov⟩

/-- n=44 exact threshold, 가정 없이 성립한다. -/
theorem erdos1011_exact_44 :
    IsLeast (Erdos1011.thresholds 5 44) ((44 - 6) ^ 2 / 4 + 6) :=
  erdos1011_exact_44_of_hard erdos1011_tenHard44

#print axioms erdos1011_hard44_case1
#print axioms erdos1011_hard44_case2
#print axioms erdos1011_hard44_case3
#print axioms erdos1011_exact_44
