import ProofLab.Erdos1011PriceBridge
import ProofLab.Erdos1011Pricing8Junction
import ProofLab.Erdos1011Pricing9
import ProofLab.Erdos1011Pricing10ModelEq
import ProofLab.Erdos1011Exact4046
import ResidualPricing
import ExteriorBudget
import UpperOddCycle
import PullSupports
import Mathlib.Data.Nat.Bitwise

/- Erdős #1011 모델 가격 검사 접합 (2026-12-20).

기존 Pricing 조각들(s=8 유효 모델 q=33, s=9 ℓ=5 universe q=48,
s=10 별 모델 q=62)을 Exact4046의 `ResidualBranchBound` 가정에
연결한다.

- 독립집합 마스크 목록 `erdos1011IndepMasks`와 그래프 독립집합족
  사이의 번역, 모델별 surplus bound.
- 라벨링된 잔여 그래프에 대한 하위경우 bound (s=9 간선 ≤15,
  s=10 별 모양 간선 ≤19, s=8 모델 간선 ≤11).
- s=8, n=46 갈래는 완전히 discharge한다: ℓ=7은 vendored
  surplus ≤31, ℓ=5 간선 ≤10은 vendored surplus ≤34,
  간선 =11은 실제 잔여 그래프를 유효 모델 마스크 e로 인코딩해
  우리 가격 검사 q=33을 적용한다 (11+33=44=허용량).
  따라서 n=46은 s=9,10 갈래만 남는다
  (`erdos1011_exact_46_of_branches_9_10`).

아직 없는 것: s=9 간선 16,17 경우와 s=10 별 모양 아닌 경우의
가격 검사, n=40..45용 더 강한 인증서. 그 갈래들은 여전히
`ResidualBranchBound` 가정으로 남아 있다.
-/

open SimpleGraph

/- ## 독립집합 마스크 번역 -/

theorem erdos1011_mem_indepMasks {s : Nat} {edges : List (Nat × Nat)}
    {m : Nat} :
    m ∈ erdos1011IndepMasks s edges ↔
      m < 2 ^ s ∧ m ≠ 0 ∧
        ∀ e ∈ edges, ¬(m.testBit e.1 ∧ m.testBit e.2) := by
  unfold erdos1011IndepMasks
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.all_eq_true]
  constructor
  · rintro ⟨hm, hne, hall⟩
    refine ⟨hm, hne, fun e he hboth => ?_⟩
    have h := hall e he
    rw [hboth.1, hboth.2] at h
    simp at h
  · rintro ⟨hm, hne, hall⟩
    refine ⟨hm, hne, fun e he => ?_⟩
    cases h1 : m.testBit e.1 <;> cases h2 : m.testBit e.2 <;>
      simp only [Bool.and_false, Bool.not_false, Bool.and_true,
        Bool.not_true, Bool.false_eq_true]
    exact (hall e he ⟨h1, h2⟩).elim

theorem erdos1011_indepMasks_nodup (s : Nat) (edges : List (Nat × Nat)) :
    (erdos1011IndepMasks s edges).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem erdos1011_indepMasks_lt {s : Nat} {edges : List (Nat × Nat)}
    {m : Nat} (hm : m ∈ erdos1011IndepMasks s edges) : m < 2 ^ s :=
  (erdos1011_mem_indepMasks.mp hm).1

/-- 그래프 K의 비어 있지 않은 독립집합족은, 간선 목록이 전부
K의 간선이면, 그 간선 목록의 독립집합 마스크 decode 족에 들어간다. -/
theorem erdos1011_subset_decodeFamily_indepMasks {s : Nat}
    {K : SimpleGraph (Fin s)} {edges : List (Nat × Nat)}
    (hedges : ∀ p ∈ edges, ∀ (h1 : p.1 < s) (h2 : p.2 < s),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    {A : Finset (Finset (Fin s))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s))) :
    A ⊆ erdos1011DecodeFamily s (erdos1011IndepMasks s edges).toFinset := by
  intro I hI
  obtain ⟨hne, hind⟩ := hA I hI
  have hmem : erdos1011Encode s I ∈ erdos1011IndepMasks s edges := by
    rw [erdos1011_mem_indepMasks]
    refine ⟨erdos1011_encode_lt s I, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hne
      intro hzero
      have hbit := erdos1011_testBit_encode (s := s) I v
      rw [hzero] at hbit
      simp [hv] at hbit
    · intro p hp hboth
      have h1 : p.1 < s := by
        by_contra hge
        have hlt : erdos1011Encode s I < 2 ^ p.1 :=
          (erdos1011_encode_lt s I).trans_le
            (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hge))
        rw [Nat.testBit_lt_two_pow hlt] at hboth
        exact absurd hboth.1 (by simp)
      have h2 : p.2 < s := by
        by_contra hge
        have hlt : erdos1011Encode s I < 2 ^ p.2 :=
          (erdos1011_encode_lt s I).trans_le
            (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hge))
        rw [Nat.testBit_lt_two_pow hlt] at hboth
        exact absurd hboth.2 (by simp)
      have hv1 : (⟨p.1, h1⟩ : Fin s) ∈ I := by
        have hbit := erdos1011_testBit_encode (s := s) I ⟨p.1, h1⟩
        rw [hboth.1] at hbit
        simpa using hbit.symm
      have hv2 : (⟨p.2, h2⟩ : Fin s) ∈ I := by
        have hbit := erdos1011_testBit_encode (s := s) I ⟨p.2, h2⟩
        rw [hboth.2] at hbit
        simpa using hbit.symm
      have hadj := hedges p hp h1 h2
      exact hind hv1 hv2 (fun heq => K.ne_of_adj hadj heq) hadj
  exact Finset.mem_image.mpr
    ⟨erdos1011Encode s I, List.mem_toFinset.mpr hmem,
      erdos1011_decode_encode I⟩

/- ## 모델별 surplus bound -/

/-- s=8 유효 모델: 가격 검사 q=33이 surplus bound가 된다. -/
theorem erdos1011_surplus_le_33_of_model8 {e : Nat} (he : e < 262144)
    (hvalid : erdos1011Valid8 e = true)
    {A B : Finset (Finset (Fin 8))}
    (hA : A ⊆ erdos1011DecodeFamily 8 (erdos1011ModelU8 e).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 8 (erdos1011ModelU8 e).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B) :
    Erdos1011.supportSurplus A B ≤ 33 := by
  have hnodup : (erdos1011ModelU8 e).Nodup := by
    rw [erdos1011_modelU8_eq_indep he hvalid]
    exact erdos1011_indepMasks_nodup 8 _
  have hu : ∀ i ∈ erdos1011ModelU8 e, i < 2 ^ 8 := by
    intro i hi
    rw [erdos1011_modelU8_eq_indep he hvalid] at hi
    exact erdos1011_indepMasks_lt hi
  exact erdos1011_supportSurplus_le_of_mask_rows hnodup hu
    erdos1011_weight16_eq_card_decode_8 hA hB hcompat
    (fun r j hr hj hjr => erdos1011_exists_price8_model he hvalid hr hj hjr)

/-- s=9, ℓ=5 universe의 부분목록 모델: q=48. -/
theorem erdos1011_surplus_le_48_of_sublist9 {u : List Nat}
    (hsub : List.Sublist u erdos1011Univ9)
    {A B : Finset (Finset (Fin 9))}
    (hA : A ⊆ erdos1011DecodeFamily 9 u.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 9 u.toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B) :
    Erdos1011.supportSurplus A B ≤ 48 := by
  have hnodup : u.Nodup := List.Sublist.nodup hsub (by
    rw [erdos1011_univ9_eq]
    exact erdos1011_indepMasks_nodup 9 _)
  have hu : ∀ i ∈ u, i < 2 ^ 9 := by
    intro i hi
    have hi9 : i ∈ erdos1011Univ9 := List.Sublist.mem hi hsub
    rw [erdos1011_univ9_eq] at hi9
    exact erdos1011_indepMasks_lt hi9
  exact erdos1011_supportSurplus_le_of_mask_rows hnodup hu
    erdos1011_weight16_eq_card_decode_9 hA hB hcompat
    (fun r j hr hj hjr => erdos1011_exists_price9_of_sublist hsub hr hj hjr)

/-- s=10 별 모델: q=62. -/
theorem erdos1011_surplus_le_62_of_star10 {idx : Nat} (hidx : idx < 400)
    {A B : Finset (Finset (Fin 10))}
    (hA : A ⊆ erdos1011DecodeFamily 10 (erdos1011ModelU10 idx).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 (erdos1011ModelU10 idx).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B) :
    Erdos1011.supportSurplus A B ≤ 62 := by
  have hnodup : (erdos1011ModelU10 idx).Nodup := by
    rw [(erdos1011_model10_eq hidx).1]
    exact erdos1011_indepMasks_nodup 10 _
  have hu : ∀ i ∈ erdos1011ModelU10 idx, i < 2 ^ 10 := by
    intro i hi
    rw [(erdos1011_model10_eq hidx).1] at hi
    exact erdos1011_indepMasks_lt hi
  exact erdos1011_supportSurplus_le_of_mask_rows hnodup hu
    erdos1011_weight16_eq_card_decode_10 hA hB hcompat
    (fun r j hr hj hjr =>
      erdos1011_exists_price10_star_model hidx hr hj hjr)

/- ## 라벨링된 잔여 그래프 하위경우 -/

/-- C5 간선 목록은 cycleGraph의 간선이다. -/
theorem erdos1011_cycle_adj_of_mem_edges_univ {s : Nat}
    {edges : List (Nat × Nat)}
    (hedges : edges = [(0,1),(1,2),(2,3),(3,4),(4,0)])
    {K : SimpleGraph (Fin s)} (hcyc : Erdos1011.cycleGraph s 5 ≤ K)
    (_hs : 5 ≤ s) :
    ∀ p ∈ edges, ∀ (h1 : p.1 < s) (h2 : p.2 < s),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  intro p hp h1 h2
  rw [hedges] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hcyc (by
      show (Erdos1011.cycleGraph s 5).Adj ⟨0, h1⟩ ⟨1, h2⟩
      unfold Erdos1011.cycleGraph Erdos1011.cycleRel
      simp [SimpleGraph.fromRel])
  · exact hcyc (by
      show (Erdos1011.cycleGraph s 5).Adj ⟨1, h1⟩ ⟨2, h2⟩
      unfold Erdos1011.cycleGraph Erdos1011.cycleRel
      simp [SimpleGraph.fromRel])
  · exact hcyc (by
      show (Erdos1011.cycleGraph s 5).Adj ⟨2, h1⟩ ⟨3, h2⟩
      unfold Erdos1011.cycleGraph Erdos1011.cycleRel
      simp [SimpleGraph.fromRel])
  · exact hcyc (by
      show (Erdos1011.cycleGraph s 5).Adj ⟨3, h1⟩ ⟨4, h2⟩
      unfold Erdos1011.cycleGraph Erdos1011.cycleRel
      simp [SimpleGraph.fromRel])
  · exact hcyc (by
      show (Erdos1011.cycleGraph s 5).Adj ⟨4, h1⟩ ⟨0, h2⟩
      unfold Erdos1011.cycleGraph Erdos1011.cycleRel
      simp [SimpleGraph.fromRel])

/-- s=9, ℓ=5 라벨링 잔여에서 간선이 15개 이하면
간선+surplus ≤ 63 (n=46 허용량). 간선 16,17 경우는 남는다. -/
theorem erdos1011_nine_labelled_le_63 {K : SimpleGraph (Fin 9)}
    [DecidableRel K.Adj] (hcyc : Erdos1011.cycleGraph 9 5 ≤ K)
    (hcard : K.edgeFinset.card ≤ 15)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 63 := by
  have hsubA : A ⊆ erdos1011DecodeFamily 9 erdos1011Univ9.toFinset := by
    rw [erdos1011_univ9_eq]
    exact erdos1011_subset_decodeFamily_indepMasks
      (erdos1011_cycle_adj_of_mem_edges_univ rfl hcyc (by norm_num)) hA
  have hsubB : B ⊆ erdos1011DecodeFamily 9 erdos1011Univ9.toFinset := by
    rw [erdos1011_univ9_eq]
    exact erdos1011_subset_decodeFamily_indepMasks
      (erdos1011_cycle_adj_of_mem_edges_univ rfl hcyc (by norm_num)) hB
  have hsur := erdos1011_surplus_le_48_of_sublist9 (List.Sublist.refl _)
    hsubA hsubB hcompat
  omega

/-- s=10 별 모양 라벨링 잔여에서 간선이 19개 이하면
간선+surplus ≤ 81 (n=46 허용량). 별 모양이 아닌 경우는 남는다. -/
theorem erdos1011_ten_star_labelled_le_81 {idx : Nat} (hidx : idx < 400)
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (hedges : ∀ p ∈ erdos1011Edges10Univ ++ erdos1011ExtraEdges10 idx,
      ∀ (h1 : p.1 < 10) (h2 : p.2 < 10), K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hcard : K.edgeFinset.card ≤ 19)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 81 := by
  have hsubA : A ⊆
      erdos1011DecodeFamily 10 (erdos1011ModelU10 idx).toFinset := by
    rw [(erdos1011_model10_eq hidx).1]
    exact erdos1011_subset_decodeFamily_indepMasks hedges hA
  have hsubB : B ⊆
      erdos1011DecodeFamily 10 (erdos1011ModelU10 idx).toFinset := by
    rw [(erdos1011_model10_eq hidx).1]
    exact erdos1011_subset_decodeFamily_indepMasks hedges hB
  have hsur := erdos1011_surplus_le_62_of_star10 hidx hsubA hsubB hcompat
  omega

/-- s=8 유효 모델 라벨링 잔여에서 간선이 11개 이하면
간선+surplus ≤ 44 (n=46 허용량). -/
theorem erdos1011_eight_model_labelled_le_44 {e : Nat} (he : e < 262144)
    (hvalid : erdos1011Valid8 e = true)
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj]
    (hedges : ∀ p ∈ erdos1011Edges8Univ ++ erdos1011ExtraEdges8 e,
      ∀ (h1 : p.1 < 8) (h2 : p.2 < 8), K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hcard : K.edgeFinset.card ≤ 11)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 44 := by
  have hsubA : A ⊆
      erdos1011DecodeFamily 8 (erdos1011ModelU8 e).toFinset := by
    rw [erdos1011_modelU8_eq_indep he hvalid]
    exact erdos1011_subset_decodeFamily_indepMasks hedges hA
  have hsubB : B ⊆
      erdos1011DecodeFamily 8 (erdos1011ModelU8 e).toFinset := by
    rw [erdos1011_modelU8_eq_indep he hvalid]
    exact erdos1011_subset_decodeFamily_indepMasks hedges hB
  have hsur := erdos1011_surplus_le_33_of_model8 he hvalid
    hsubA hsubB hcompat
  omega

/- ## 라벨링 bound에서 갈래 bound로 -/

/-- 라벨링된 잔여 bound가 허용량 안에 들면 갈래 bound가 된다.
s=9,10의 남은 하위경우가 닫히면 이 형태로 꽂으면 된다. -/
theorem erdos1011_branchBound_of_labelled {n s q : Nat}
    (hq : (n - s) ^ 2 / 4 + q ≤ (n - 6) ^ 2 / 4 + 5)
    (h : ∀ {H : SimpleGraph (Fin n)} {u v : Fin n},
      Erdos1011.HighExtremal 5 n H → H.Adj u v →
      (∀ K a b, (K, (a, b)) ∈ Erdos1011.HighExtremalEdgePairs 5 n →
        Erdos1011.degreeSumPair (K, (a, b)) ≤
          Erdos1011.degreeSumPair (H, (u, v))) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideASet H u v) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideBSet H u v) →
      (Erdos1011.residualSet H u v).ncard = s →
      ∀ [DecidableRel H.Adj], ∃ f : Fin s ↪ Fin n, Set.range f = Erdos1011.residualSet H u v ∧
        ∀ A B : Finset (Finset (Fin s)),
          (∀ I ∈ A, I.Nonempty ∧
            (H.comap f).IsIndepSet (I : Set (Fin s))) →
          (∀ I ∈ B, I.Nonempty ∧
            (H.comap f).IsIndepSet (I : Set (Fin s))) →
          Erdos1011.DegreeCompatible A B →
          (H.comap f).edgeFinset.card +
            Erdos1011.supportSurplus A B ≤ q) :
    Erdos1011.Five.ResidualBranchBound n s := by
  intro H u v hH huv hD hA hB hs
  classical
  obtain ⟨f, hr, hbound⟩ := h hH huv hD hA hB hs
  exact (Erdos1011.Extension.upper_of_labelled_residual
    hH huv hD hA hB hs f hr hbound).trans hq

/- ## s=8 실제 잔여 그래프의 모델 인코딩 -/

/-- 후보 간선 k가 K에 있는가. -/
def erdos1011Cand8 (K : SimpleGraph (Fin 8)) [DecidableRel K.Adj]
    (k : Nat) : Bool :=
  match erdos1011Possible8[k]? with
  | some (u, v) => decide (K.Adj (Fin.ofNat 8 u) (Fin.ofNat 8 v))
  | none => false

/-- K의 추가 간선 마스크: 후보 간선 중 K에 있는 것들의 비트 OR. -/
def erdos1011Encode8 (K : SimpleGraph (Fin 8)) [DecidableRel K.Adj] :
    Nat :=
  (((List.range 18).filter (erdos1011Cand8 K)).map fun k => 2 ^ k).foldl
    (· ||| ·) 0

theorem erdos1011_testBit_foldl_or (l : List Nat) (acc k : Nat) :
    (l.foldl (· ||| ·) acc).testBit k =
      (acc.testBit k || l.any fun i => i.testBit k) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    simp [Nat.testBit_or, Bool.or_assoc, Bool.or_left_comm]

theorem erdos1011_testBit_encode8 {K : SimpleGraph (Fin 8)}
    [DecidableRel K.Adj] {k : Nat} (hk : k < 18) :
    (erdos1011Encode8 K).testBit k = erdos1011Cand8 K k := by
  unfold erdos1011Encode8
  rw [erdos1011_testBit_foldl_or]
  have hzero : (0 : Nat).testBit k = false := by
    simp [Nat.testBit, Nat.zero_shiftRight]
  rw [hzero, Bool.false_or]
  simp only [List.any_map, Function.comp_def]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hbit⟩
    rw [List.mem_filter, List.mem_range] at hi
    have hik : i = k := by
      by_contra hne
      rw [Nat.testBit_two_pow_of_ne hne] at hbit
      simp at hbit
    subst hik
    exact hi.2
  · intro hk2
    exact ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, hk2⟩,
      Nat.testBit_two_pow_self⟩

theorem erdos1011_encode8_lt (K : SimpleGraph (Fin 8))
    [DecidableRel K.Adj] : erdos1011Encode8 K < 262144 := by
  have h : ∀ (l : List Nat) (acc : Nat), acc < 262144 →
      (∀ i ∈ l, i < 262144) → l.foldl (· ||| ·) acc < 262144 := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a l ih =>
      intro acc hacc hl
      apply ih
      · exact Nat.or_lt_two_pow (n := 18) hacc (hl a List.mem_cons_self)
      · exact fun i hi => hl i (List.mem_cons_of_mem a hi)
  unfold erdos1011Encode8
  apply h
  · norm_num
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_filter, List.mem_range] at hk
    calc 2 ^ k < 2 ^ 18 :=
          Nat.pow_lt_pow_right (by norm_num) hk.1
      _ = 262144 := by norm_num

/- weight16의 바이트 분해. 16비트 전체를 한 번에 검사하면
커널 메모리가 초과하므로 4096개씩 배치로 나눈다. -/

def erdos1011CheckW16Byte (lo count : Nat) : Bool :=
  (List.range count).all fun k =>
    let m := lo + k
    erdos1011Weight16 m ==
      erdos1011Weight16 (m &&& 255) +
        erdos1011Weight16 ((m >>> 8) &&& 255)

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_0 :
    erdos1011CheckW16Byte 0 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_4096 :
    erdos1011CheckW16Byte 4096 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_8192 :
    erdos1011CheckW16Byte 8192 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_12288 :
    erdos1011CheckW16Byte 12288 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_16384 :
    erdos1011CheckW16Byte 16384 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_20480 :
    erdos1011CheckW16Byte 20480 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_24576 :
    erdos1011CheckW16Byte 24576 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_28672 :
    erdos1011CheckW16Byte 28672 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_32768 :
    erdos1011CheckW16Byte 32768 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_36864 :
    erdos1011CheckW16Byte 36864 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_40960 :
    erdos1011CheckW16Byte 40960 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_45056 :
    erdos1011CheckW16Byte 45056 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_49152 :
    erdos1011CheckW16Byte 49152 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_53248 :
    erdos1011CheckW16Byte 53248 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_57344 :
    erdos1011CheckW16Byte 57344 4096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_w16byte_batch_61440 :
    erdos1011CheckW16Byte 61440 4096 = true := by
  decide +kernel

theorem erdos1011_w16byte_spec {lo m : Nat}
    (h : erdos1011CheckW16Byte lo 4096 = true)
    (hm : lo ≤ m ∧ m < lo + 4096) :
    erdos1011Weight16 m =
      erdos1011Weight16 (m &&& 255) +
        erdos1011Weight16 ((m >>> 8) &&& 255) := by
  unfold erdos1011CheckW16Byte at h
  have h1 := erdos1011_all_true h
    (x := m - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (m - lo) = m by omega] at h1
  simpa using h1

theorem erdos1011_weight16_byte_split {m : Nat} (hm : m < 65536) :
    erdos1011Weight16 m =
      erdos1011Weight16 (m &&& 255) +
        erdos1011Weight16 ((m >>> 8) &&& 255) := by
  have hcases : (0 ≤ m ∧ m < 4096) ∨
      (4096 ≤ m ∧ m < 8192) ∨
      (8192 ≤ m ∧ m < 12288) ∨
      (12288 ≤ m ∧ m < 16384) ∨
      (16384 ≤ m ∧ m < 20480) ∨
      (20480 ≤ m ∧ m < 24576) ∨
      (24576 ≤ m ∧ m < 28672) ∨
      (28672 ≤ m ∧ m < 32768) ∨
      (32768 ≤ m ∧ m < 36864) ∨
      (36864 ≤ m ∧ m < 40960) ∨
      (40960 ≤ m ∧ m < 45056) ∨
      (45056 ≤ m ∧ m < 49152) ∨
      (49152 ≤ m ∧ m < 53248) ∨
      (53248 ≤ m ∧ m < 57344) ∨
      (57344 ≤ m ∧ m < 61440) ∨
      (61440 ≤ m ∧ m < 65536) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_0 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_4096 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_8192 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_12288 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_16384 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_20480 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_24576 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_28672 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_32768 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_36864 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_40960 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_45056 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_49152 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_53248 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_57344 h
  · exact erdos1011_w16byte_spec erdos1011_w16byte_batch_61440 h

theorem erdos1011_decode_card_eq_length_filter (s m : Nat) :
    (erdos1011Decode s m).card =
      ((List.range s).filter fun k => m.testBit k).length := by
  have hlen : ((List.range s).filter fun k => m.testBit k).length =
      ∑ k ∈ Finset.range s, if m.testBit k then 1 else 0 := by
    rw [← Finset.card_filter]
    have h1 : (Finset.range s).filter (fun k => m.testBit k = true) =
        ((List.range s).filter fun k => m.testBit k).toFinset := by
      ext k
      simp
    rw [h1, List.toFinset_card_of_nodup
      (List.Nodup.filter _ List.nodup_range)]
  rw [hlen]
  unfold erdos1011Decode
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun k => if m.testBit k then 1 else 0)]

theorem erdos1011_length_filter_congr {α : Type} {l : List α}
    {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    rw [ha]
    by_cases hqa : q a = true <;> simp [hqa, ih']

/-- 18비트 마스크의 popcount는 켜진 비트 수와 같다. -/
theorem erdos1011_popcount8_eq_length_filter {e : Nat}
    (he : e < 262144) :
    erdos1011Popcount8 e =
      ((List.range 18).filter fun k => e.testBit k).length := by
  have hbyte : ∀ b : Nat, b < 256 →
      erdos1011Weight16 b =
        ((List.range 8).filter fun k => b.testBit k).length := by
    intro b hb
    rw [erdos1011_weight16_eq_card_decode_8 b hb,
      erdos1011_decode_card_eq_length_filter]
  have hlow : erdos1011Weight16 (e &&& 65535) =
      ((List.range 8).filter fun k => e.testBit k).length +
        ((List.range 8).filter fun k => e.testBit (k + 8)).length := by
    rw [erdos1011_weight16_byte_split (by
      have := @Nat.and_le_right e 65535
      omega)]
    have hmask1 : (e &&& 65535) &&& 255 = e &&& 255 := by
      rw [Nat.and_assoc]
      norm_num
    have hmask2 : ((e &&& 65535) >>> 8) &&& 255 = (e >>> 8) &&& 255 := by
      rw [Nat.shiftRight_and_distrib, Nat.and_assoc]
      norm_num
    rw [hmask1, hmask2,
      hbyte _ (by have := @Nat.and_le_right e 255; omega),
      hbyte _ (by have := @Nat.and_le_right (e >>> 8) 255; omega)]
    have h255 : ∀ k, k < 8 → Nat.testBit 255 k = true := by
      intro k hk
      rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num,
        Nat.testBit_two_pow_sub_one]
      simp [hk]
    congr 1
    · apply erdos1011_length_filter_congr
      intro k hk
      rw [List.mem_range] at hk
      simp [Nat.testBit_and, h255 k hk]
    · apply erdos1011_length_filter_congr
      intro k hk
      rw [List.mem_range] at hk
      simp [Nat.testBit_and, Nat.testBit_shiftRight, h255 k hk,
        Nat.add_comm]
  have hhigh : erdos1011Weight16 (e >>> 16) =
      (if e.testBit 16 then 1 else 0) + (if e.testBit 17 then 1 else 0) := by
    have hlt : e >>> 16 < 256 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      norm_num
      omega
    rw [hbyte _ hlt]
    have h2 : ∀ k, 2 ≤ k → k < 8 → (e >>> 16).testBit k = false := by
      intro k hk2 hk8
      rw [Nat.testBit_shiftRight]
      apply Nat.testBit_lt_two_pow
      calc e < 2 ^ 18 := he
        _ ≤ 2 ^ (16 + k) :=
            Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    rw [hrange]
    simp only [List.filter_cons, List.filter_nil]
    rw [h2 2 (by norm_num) (by norm_num), h2 3 (by norm_num) (by norm_num),
      h2 4 (by norm_num) (by norm_num), h2 5 (by norm_num) (by norm_num),
      h2 6 (by norm_num) (by norm_num), h2 7 (by norm_num) (by norm_num)]
    simp only [Nat.testBit_shiftRight]
    cases e.testBit (16 + 0) <;> cases e.testBit (16 + 1) <;> simp
  have hsplit : ((List.range 18).filter fun k => e.testBit k).length =
      ((List.range 8).filter fun k => e.testBit k).length +
        ((List.range 8).filter fun k => e.testBit (k + 8)).length +
        ((if e.testBit 16 then 1 else 0) +
          (if e.testBit 17 then 1 else 0)) := by
    have hrange : List.range 18 =
        List.range 8 ++ (List.range 8).map (· + 8) ++ [16, 17] := by
      decide
    rw [hrange, List.filter_append, List.filter_append,
      List.length_append, List.length_append, List.filter_map,
      List.length_map]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · apply erdos1011_length_filter_congr
      intro k _
      simp
    · simp only [List.filter_cons, List.filter_nil]
      cases e.testBit 16 <;> cases e.testBit 17 <;> simp
  unfold erdos1011Popcount8
  rw [hlow, hhigh, hsplit]

theorem erdos1011_length_filter_range_eq_sum (s : Nat) (p : Nat → Bool) :
    ((List.range s).filter p).length =
      ∑ k ∈ Finset.range s, if p k then 1 else 0 := by
  rw [← Finset.card_filter]
  have h1 : (Finset.range s).filter (fun k => p k = true) =
      ((List.range s).filter p).toFinset := by
    ext k
    simp
  rw [h1, List.toFinset_card_of_nodup
    (List.Nodup.filter _ List.nodup_range)]

theorem erdos1011_ite_decide (p : Prop) [Decidable p] :
    (if decide p then (1 : Nat) else 0) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

/-- 간선 11개, C5 포함, 삼각형 없음이면 추가 간선은 정확히
6개이다. 간선 수를 순서쌍 합으로 세어 확인한다. -/
theorem erdos1011_count_cand8 {K : SimpleGraph (Fin 8)}
    [DecidableRel K.Adj] (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    (hcard : K.edgeFinset.card = 11) :
    ((List.range 18).filter (erdos1011Cand8 K)).length = 6 := by
  have hadj01 : K.Adj 0 1 := hcyc (by decide)
  have hadj12 : K.Adj 1 2 := hcyc (by decide)
  have hadj23 : K.Adj 2 3 := hcyc (by decide)
  have hadj34 : K.Adj 3 4 := hcyc (by decide)
  have hadj40 : K.Adj 4 0 := hcyc (by decide)
  have hdiag02 : ¬K.Adj 0 2 := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hadj01, h, hadj12⟩)
  have hdiag03 : ¬K.Adj 0 3 := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hadj40.symm, h, hadj34.symm⟩)
  have hdiag13 : ¬K.Adj 1 3 := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hadj12, h, hadj23⟩)
  have hdiag14 : ¬K.Adj 1 4 := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨h, hadj01.symm, hadj40⟩)
  have hdiag24 : ¬K.Adj 2 4 := fun h =>
    htri _ (is3Clique_triple_iff.mpr ⟨hadj23, h, hadj34⟩)
  have hif01 : (if K.Adj 0 1 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj01
  have hif10 : (if K.Adj 1 0 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj01.symm
  have hif12 : (if K.Adj 1 2 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj12
  have hif21 : (if K.Adj 2 1 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj12.symm
  have hif23 : (if K.Adj 2 3 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj23
  have hif32 : (if K.Adj 3 2 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj23.symm
  have hif34 : (if K.Adj 3 4 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj34
  have hif43 : (if K.Adj 4 3 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj34.symm
  have hif40 : (if K.Adj 4 0 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj40
  have hif04 : (if K.Adj 0 4 then (1 : Nat) else 0) = 1 :=
    ite_eq_left hadj40.symm
  have hif02 : (if K.Adj 0 2 then (1 : Nat) else 0) = 0 :=
    ite_eq_right hdiag02
  have hif20 : (if K.Adj 2 0 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => hdiag02 h.symm)
  have hif03 : (if K.Adj 0 3 then (1 : Nat) else 0) = 0 :=
    ite_eq_right hdiag03
  have hif30 : (if K.Adj 3 0 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => hdiag03 h.symm)
  have hif13 : (if K.Adj 1 3 then (1 : Nat) else 0) = 0 :=
    ite_eq_right hdiag13
  have hif31 : (if K.Adj 3 1 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => hdiag13 h.symm)
  have hif14 : (if K.Adj 1 4 then (1 : Nat) else 0) = 0 :=
    ite_eq_right hdiag14
  have hif41 : (if K.Adj 4 1 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => hdiag14 h.symm)
  have hif24 : (if K.Adj 2 4 then (1 : Nat) else 0) = 0 :=
    ite_eq_right hdiag24
  have hif42 : (if K.Adj 4 2 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => hdiag24 h.symm)
  have hif00 : (if K.Adj 0 0 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif11 : (if K.Adj 1 1 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif22 : (if K.Adj 2 2 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif33 : (if K.Adj 3 3 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif44 : (if K.Adj 4 4 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif55 : (if K.Adj 5 5 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif66 : (if K.Adj 6 6 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hif77 : (if K.Adj 7 7 then (1 : Nat) else 0) = 0 :=
    ite_eq_right (fun h => K.ne_of_adj h rfl)
  have hcand0 : erdos1011Cand8 K 0 = decide (K.Adj 0 5) := rfl
  have hcand1 : erdos1011Cand8 K 1 = decide (K.Adj 0 6) := rfl
  have hcand2 : erdos1011Cand8 K 2 = decide (K.Adj 0 7) := rfl
  have hcand3 : erdos1011Cand8 K 3 = decide (K.Adj 1 5) := rfl
  have hcand4 : erdos1011Cand8 K 4 = decide (K.Adj 1 6) := rfl
  have hcand5 : erdos1011Cand8 K 5 = decide (K.Adj 1 7) := rfl
  have hcand6 : erdos1011Cand8 K 6 = decide (K.Adj 2 5) := rfl
  have hcand7 : erdos1011Cand8 K 7 = decide (K.Adj 2 6) := rfl
  have hcand8 : erdos1011Cand8 K 8 = decide (K.Adj 2 7) := rfl
  have hcand9 : erdos1011Cand8 K 9 = decide (K.Adj 3 5) := rfl
  have hcand10 : erdos1011Cand8 K 10 = decide (K.Adj 3 6) := rfl
  have hcand11 : erdos1011Cand8 K 11 = decide (K.Adj 3 7) := rfl
  have hcand12 : erdos1011Cand8 K 12 = decide (K.Adj 4 5) := rfl
  have hcand13 : erdos1011Cand8 K 13 = decide (K.Adj 4 6) := rfl
  have hcand14 : erdos1011Cand8 K 14 = decide (K.Adj 4 7) := rfl
  have hcand15 : erdos1011Cand8 K 15 = decide (K.Adj 5 6) := rfl
  have hcand16 : erdos1011Cand8 K 16 = decide (K.Adj 5 7) := rfl
  have hcand17 : erdos1011Cand8 K 17 = decide (K.Adj 6 7) := rfl
  have hsum : (∑ p : Fin 8 × Fin 8,
      (if K.Adj p.1 p.2 then 1 else 0)) = 22 := by
    have h := SimpleGraph.two_mul_card_edgeFinset (G := K)
    rw [hcard, Finset.card_filter] at h
    have h22 : (2 : Nat) * 11 = 22 := rfl
    rw [h22] at h
    rw [← h]
  have hexpand : (∑ p : Fin 8 × Fin 8,
        (if K.Adj p.1 p.2 then 1 else 0)) =
      ∑ x : Fin 8, ∑ y : Fin 8, (if K.Adj x y then 1 else 0) := by
    simp only [Fintype.sum_prod_type]
  rw [hexpand] at hsum
  simp only [Fin.sum_univ_eight] at hsum
  have hcomm : ∀ x y : Fin 8,
      (if K.Adj x y then (1 : Nat) else 0) =
        if K.Adj y x then 1 else 0 := by
    intro x y
    by_cases h : K.Adj x y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  simp only [hcomm 1 0, hcomm 2 0, hcomm 2 1, hcomm 3 0, hcomm 3 1, hcomm 3 2, hcomm 4 0, hcomm 4 1, hcomm 4 2, hcomm 4 3, hcomm 5 0, hcomm 5 1, hcomm 5 2, hcomm 5 3, hcomm 5 4, hcomm 6 0, hcomm 6 1, hcomm 6 2, hcomm 6 3, hcomm 6 4, hcomm 6 5, hcomm 7 0, hcomm 7 1, hcomm 7 2, hcomm 7 3, hcomm 7 4, hcomm 7 5, hcomm 7 6] at hsum
  simp only [hif01, hif12, hif23, hif34, hif04, hif02, hif03, hif13, hif14, hif24, hif00, hif11, hif22, hif33, hif44, hif55, hif66, hif77] at hsum
  rw [erdos1011_length_filter_range_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcand0, hcand1, hcand2, hcand3, hcand4, hcand5, hcand6, hcand7, hcand8, hcand9, hcand10, hcand11, hcand12, hcand13, hcand14, hcand15, hcand16, hcand17,
    erdos1011_ite_decide]
  omega

/-- 인코딩된 모델의 인접 판정이 참이면 실제 그래프에서도
인접하다. -/
theorem erdos1011_adj8_imp {K : SimpleGraph (Fin 8)}
    [DecidableRel K.Adj] (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    {u v : Nat} (hu : u < 8) (hv : v < 8) (hne : u ≠ v)
    (h : erdos1011Adj8 (erdos1011Encode8 K) u v = true) :
    K.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold erdos1011Adj8 at h
  rw [Bool.or_eq_true] at h
  rcases h with htable | hedge
  · have htable' : ∀ a b : Fin 8,
        ((erdos1011AdjTable8 >>> (a.val * 8 + b.val)) &&& 1) = 1 →
        (a.val, b.val) ∈ erdos1011Edges8Univ ∨
          (b.val, a.val) ∈ erdos1011Edges8Univ := by
      intro a b h
      fin_cases a <;> fin_cases b <;> revert h <;> decide
    rcases htable' ⟨u, hu⟩ ⟨v, hv⟩ (beq_iff_eq.mp htable) with
      hmem | hmem
    · exact erdos1011_cycle_adj_of_mem_edges_univ rfl hcyc
        (by norm_num) (u, v) hmem hu hv
    · exact (erdos1011_cycle_adj_of_mem_edges_univ rfl hcyc
        (by norm_num) (v, u) hmem hv hu).symm
  · simp only [bne_iff_ne, ne_eq] at hedge
    set a := min u v with ha_def
    set b := max u v with hb_def
    have hab : a < b := by omega
    have hb8 : b < 8 := by omega
    have ha8 : a < 8 := by omega
    by_cases hb5 : 5 ≤ b
    · have hedgebit : ∀ x y : Fin 8, x.val < y.val → 5 ≤ y.val →
          ∃ k, k < 18 ∧ erdos1011Possible8[k]? = some (x.val, y.val) ∧
            erdos1011EdgeBit8 x.val y.val = 2 ^ k := by decide
      obtain ⟨k, hk, hpk, hbit⟩ := hedgebit ⟨a, ha8⟩ ⟨b, hb8⟩ hab hb5
      rw [hbit, Nat.and_two_pow] at hedge
      have htest : (erdos1011Encode8 K).testBit k = true := by
        cases ht : (erdos1011Encode8 K).testBit k with
        | false => simp [ht] at hedge
        | true => rfl
      rw [erdos1011_testBit_encode8 hk] at htest
      unfold erdos1011Cand8 at htest
      rw [hpk] at htest
      have hadj : K.Adj ⟨a, ha8⟩ ⟨b, hb8⟩ := by
        have hdec := of_decide_eq_true htest
        convert hdec using 2 <;>
          first
            | exact (Nat.mod_eq_of_lt ha8).symm
            | exact (Nat.mod_eq_of_lt hb8).symm
      by_cases huv : u < v
      · have hmin : a = u := by simp [ha_def, min_eq_left huv.le]
        have hmax : b = v := by simp [hb_def, max_eq_right huv.le]
        have e1 : (⟨a, ha8⟩ : Fin 8) = ⟨u, hu⟩ := Fin.ext hmin
        have e2 : (⟨b, hb8⟩ : Fin 8) = ⟨v, hv⟩ := Fin.ext hmax
        rw [e1, e2] at hadj
        exact hadj
      · have hvu : v < u := by omega
        have hmin : a = v := by simp [ha_def, min_eq_right hvu.le]
        have hmax : b = u := by simp [hb_def, max_eq_left hvu.le]
        have e1 : (⟨a, ha8⟩ : Fin 8) = ⟨v, hv⟩ := Fin.ext hmin
        have e2 : (⟨b, hb8⟩ : Fin 8) = ⟨u, hu⟩ := Fin.ext hmax
        rw [e1, e2] at hadj
        exact hadj.symm
    · have hbit0 : erdos1011EdgeBit8 a b = 0 := by
        unfold erdos1011EdgeBit8
        simp [hb5]
      rw [hbit0] at hedge
      simp at hedge

theorem erdos1011_triangleFree8_encode {K : SimpleGraph (Fin 8)}
    [DecidableRel K.Adj] (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K) :
    erdos1011TriangleFree8 (erdos1011Encode8 K) = true := by
  unfold erdos1011TriangleFree8
  rw [List.all_eq_true]
  intro t ht
  have htriples : ∀ t ∈ erdos1011Triples8,
      t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8 ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by decide
  obtain ⟨h1, h2, h3, hne12, hne13, hne23⟩ := htriples t ht
  by_cases ha : erdos1011Adj8 (erdos1011Encode8 K) t.1 t.2.1 = true ∧
      erdos1011Adj8 (erdos1011Encode8 K) t.2.1 t.2.2 = true ∧
      erdos1011Adj8 (erdos1011Encode8 K) t.1 t.2.2 = true
  · exfalso
    exact htri _ (is3Clique_triple_iff.mpr
      ⟨erdos1011_adj8_imp hcyc h1 h2 hne12 ha.1,
       erdos1011_adj8_imp hcyc h1 h3 hne13 ha.2.2,
       erdos1011_adj8_imp hcyc h2 h3 hne23 ha.2.1⟩)
  · cases hb : erdos1011Adj8 (erdos1011Encode8 K) t.1 t.2.1 &&
        erdos1011Adj8 (erdos1011Encode8 K) t.2.1 t.2.2 &&
        erdos1011Adj8 (erdos1011Encode8 K) t.1 t.2.2 with
    | false => rfl
    | true =>
      exfalso
      apply ha
      rw [Bool.and_eq_true, Bool.and_eq_true] at hb
      exact ⟨hb.1.1, hb.1.2, hb.2⟩

/-- 간선 11개인 ℓ=5 잔여 그래프는 유효 모델로 인코딩된다. -/
theorem erdos1011_encode8_spec {K : SimpleGraph (Fin 8)}
    [DecidableRel K.Adj] (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    (hcard : K.edgeFinset.card = 11) :
    ∃ e, e < 262144 ∧ erdos1011Valid8 e = true ∧
      ∀ p ∈ erdos1011Edges8Univ ++ erdos1011ExtraEdges8 e,
        ∀ (h1 : p.1 < 8) (h2 : p.2 < 8), K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  refine ⟨erdos1011Encode8 K, erdos1011_encode8_lt K, ?_, ?_⟩
  · rw [erdos1011_valid8_iff (erdos1011_encode8_lt K)]
    constructor
    · rw [erdos1011_popcount8_eq_length_filter (erdos1011_encode8_lt K)]
      have hfilter : ((List.range 18).filter
            fun k => (erdos1011Encode8 K).testBit k) =
          (List.range 18).filter (erdos1011Cand8 K) := by
        apply List.filter_congr
        intro k hk
        rw [List.mem_range] at hk
        exact erdos1011_testBit_encode8 hk
      rw [hfilter]
      exact erdos1011_count_cand8 htri hcyc hcard
    · exact erdos1011_triangleFree8_encode htri hcyc
  · intro p hp h1 h2
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact erdos1011_cycle_adj_of_mem_edges_univ rfl hcyc
        (by norm_num) p hp h1 h2
    · unfold erdos1011ExtraEdges8 at hp
      rw [List.mem_filterMap] at hp
      obtain ⟨k, hk, hpk⟩ := hp
      rw [List.mem_range] at hk
      by_cases htest : (erdos1011Encode8 K).testBit k = true
      · rw [ite_eq_left htest] at hpk
        rw [erdos1011_testBit_encode8 hk] at htest
        unfold erdos1011Cand8 at htest
        rw [hpk] at htest
        have hadj := of_decide_eq_true htest
        convert hadj using 2 <;>
          first
            | exact (Nat.mod_eq_of_lt h1).symm
            | exact (Nat.mod_eq_of_lt h2).symm
      · rw [ite_eq_right htest] at hpk
        simp at hpk

/- ## s=8, n=46 갈래 discharge -/

theorem erdos1011_comap_card_eq_induce_card {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n} (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v)
    [DecidableRel H.Adj] :
    (H.comap f).edgeFinset.card =
      (H.induce (Erdos1011.residualFinset H u v :
        Set (Fin n))).edgeFinset.card := by
  classical
  have iso : H.comap f ≃g H.induce (Set.range f) :=
    (Embedding.comap f H).isoInduceRange
  have eq : Set.range f =
      (Erdos1011.residualFinset H u v : Set (Fin n)) :=
    hr.trans (Set.ext fun _ => Erdos1011.mem_residualFinset_iff.symm)
  rw [eq] at iso
  exact iso.card_edgeFinset_eq

/-- s=8, n=46 갈래는 가정 없이 성립한다. ℓ=7은 vendored
surplus ≤31, ℓ=5 간선 ≤10은 vendored surplus ≤34,
간선 =11은 모델 가격 검사 surplus ≤33을 쓴다. -/
theorem erdos1011_eight_branch_46 :
    Erdos1011.Five.ResidualBranchBound 46 8 := by
  intro H u v hH huv hD hA hB hs
  classical
  have shape : Erdos1011.Extension.EightModels.PentagonShape := by
    intro K _ ht hc
    exact Erdos1011.Extension.EightModels.small_or_core_of_pentagon K ht hc
  have few := Erdos1011.Extension.EightModels.residual_edges_le_eleven
    shape hH.1 huv hs
  have compat := Erdos1011.degreeCompatible_of_degree_sum_max
    hH huv hD hA hB
  obtain ⟨ℓ, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  have hℓ : ℓ = 5 ∨ ℓ = 7 := by
    obtain ⟨a, ha⟩ := hodd
    omega
  rcases hℓ with rfl | rfl
  · by_cases hcard : (H.comap f).edgeFinset.card ≤ 10
    · have sur := Erdos1011.kernel_supportSurplus_le_of_cycle_embedding
        hH.1.1 f hr hcycle compat
        (fun ha hb hc =>
          Erdos1011.Packing.Uniform.EightFive.supportSurplus_le_34
            ha hb hc)
      have hcard' : (H.induce (Erdos1011.residualFinset H u v :
            Set (Fin 46))).edgeFinset.card ≤ 10 := by
        have heq := erdos1011_comap_card_eq_induce_card f hr
        omega
      have bound := Erdos1011.upper_of_residual_terms
        hH huv hA hB hcard' sur
      rw [hs] at bound
      exact bound.trans (by decide)
    · have hcard11 : (H.comap f).edgeFinset.card = 11 := by
        have heq := erdos1011_comap_card_eq_induce_card f hr
        omega
      have hcyc : Erdos1011.cycleGraph 8 5 ≤ H.comap f :=
        fun x y h => hcycle h
      have htri : (H.comap f).CliqueFree 3 :=
        hH.1.1.comap (Embedding.comap f H).isContained
      obtain ⟨e, he, hvalid, hedges⟩ :=
        erdos1011_encode8_spec htri hcyc hcard11
      have sur : Erdos1011.supportSurplus
            (Erdos1011.supportFamilyA H u v)
            (Erdos1011.supportFamilyB H u v) ≤ 33 := by
        apply Erdos1011.Extension.bound_of_independent_families
          H hH.1.1 f hr compat
        intro A B hAi hBi hDC
        have h := erdos1011_eight_model_labelled_le_44 he hvalid hedges
          (le_of_eq hcard11) hAi hBi hDC
        omega
      have bound := Erdos1011.upper_of_residual_terms
        hH huv hA hB few sur
      rw [hs] at bound
      exact bound.trans (by decide)
  · have sur := Erdos1011.kernel_supportSurplus_le_of_cycle_embedding
      hH.1.1 f hr hcycle compat
      (fun ha hb hc =>
        Erdos1011.Packing.Uniform.Uniform8C7.surplus ha hb hc)
    have bound := Erdos1011.upper_of_residual_terms
      hH huv hA hB few sur
    rw [hs] at bound
    exact bound.trans (by decide)

/-- n=46은 s=9,10 갈래만 남는다. -/
theorem erdos1011_exact_46_of_branches_9_10
    (h9 : Erdos1011.Five.ResidualBranchBound 46 9)
    (h10 : Erdos1011.Five.ResidualBranchBound 46 10) :
    IsLeast (Erdos1011.thresholds 5 46) ((46 - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_40_46_of_branches_8_9_10
    (by norm_num) (by norm_num) erdos1011_eight_branch_46 h9 h10

#print axioms erdos1011_eight_branch_46
#print axioms erdos1011_exact_46_of_branches_9_10
