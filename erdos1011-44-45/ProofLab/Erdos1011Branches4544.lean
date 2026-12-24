import ProofLab.Erdos1011UniverseJunction
import ProofLab.Erdos1011U8L5Q31Hit
import ProofLab.Erdos1011U8L5Q32Common
import ProofLab.Erdos1011U10L5Ext6Common
import ProofLab.Erdos1011U8L5Q31ACommon
import ProofLab.Erdos1011U8L5Q31BCommon
import ProofLab.Erdos1011U10L9Common

/- Erdős #1011, n=45,44 갈래 접합 (2026-12-20).

universe 인증서(Erdos1011UniverseJunction)와 이항 refined 가격
(Erdos1011BinomialRefined)을 라벨링된 잔여 bound로 조립한다.
coverage는 pulled B 족에서 도출한다
(`erdos1011_pulledB_coverage`).

허용량 e(R)+surplus: n=45에서 s=8,9,10에 43,61,79,
n=44에서 42,60,77. s=8은 42, s=9는 60까지 닫히므로 두 n 모두
쓴다. s=10은 n=45가 닫히고, n=44는 아래 세 하위경우가 남는다
(`Erdos1011TenHard44`, 완성으로 인용 금지):
- ℓ=7, 외곽 무간선, e=19, surplus≤58 필요 (universe는 59).
- ℓ=5, 외곽 무간선, e=15, surplus≤62 필요 (universe는 63).
- ℓ=5, cap≤5, e=20, surplus≤57 필요 (cap 가격은 58).
-/

open SimpleGraph

/- ## 공통 보조정리 -/

theorem erdos1011_mem_cycleVertices_iff {s ell : Nat} (h : ell ≤ s)
    {x : Fin s} :
    x ∈ Erdos1011.Extension.cycleVertices h ↔ x.val < ell := by
  unfold Erdos1011.Extension.cycleVertices
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩

/-- 외곽 간선이 있거나, 간선 수가 외곽 무간선 bound 이하이다. -/
theorem erdos1011_ext_edge_or_edges_le {s ell : Nat}
    (hell : 2 ≤ ell) (hells : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph s ell ≤ K) :
    (∃ x y : Fin s, ell ≤ x.val ∧ x.val < y.val ∧ K.Adj x y) ∨
      (∀ x y : Fin s, ell ≤ x.val → x.val < y.val → ¬K.Adj x y) ∧
      K.edgeFinset.card ≤
        ell * (ell / 2) / 2 + (s - ell) * (ell / 2) := by
  by_cases hext : ∃ x y : Fin s,
      ell ≤ x.val ∧ x.val < y.val ∧ K.Adj x y
  · exact Or.inl hext
  · right
    refine ⟨fun x y hx hxy hadj => hext ⟨x, y, hx, hxy, hadj⟩, ?_⟩
    have hadj0 : Erdos1011.adjPairCount K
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
      apply hext
      rcases lt_trichotomy x.val y.val with h | h | h
      · exact ⟨x, y, hx, h, hadj⟩
      · exact absurd (Fin.ext h) hadj.ne
      · exact ⟨y, x, hy, h, hadj.symm⟩
    have h := Erdos1011.Extension.edges_from_cycle_incidence
      hell hells K htri hcyc (k := 0) (by rw [hadj0])
    simpa using h

/-- 외곽 순서쌍 수는 외곽 정점 수로 bound된다. -/
theorem erdos1011_adjPairCount_compl_le {s ell : Nat}
    (hells : ell ≤ s) {K : SimpleGraph (Fin s)}
    [DecidableRel K.Adj] :
    Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices hells)ᶜ
        (Erdos1011.Extension.cycleVertices hells)ᶜ ≤
      (s - ell) * (s - ell - 1) := by
  classical
  set B := (Erdos1011.Extension.cycleVertices hells)ᶜ with hB
  have hcard : B.card = s - ell := by
    rw [hB, Finset.card_compl]
    simp [Erdos1011.Extension.cycleVertices]
  unfold Erdos1011.adjPairCount
  calc (∑ x ∈ B, ∑ y ∈ B, if K.Adj x y then 1 else 0)
      ≤ ∑ _x ∈ B, (B.card - 1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hsplit := Finset.add_sum_erase B
          (fun y => if K.Adj x y then 1 else 0) hx
        have hxx : (if K.Adj x x then 1 else 0) = 0 :=
          ite_eq_right (fun h => K.ne_of_adj h rfl)
        rw [hxx, zero_add] at hsplit
        rw [← hsplit]
        calc (∑ y ∈ B.erase x, if K.Adj x y then 1 else 0)
            ≤ ∑ _y ∈ B.erase x, 1 :=
              Finset.sum_le_sum fun y _ => by
                split <;> omega
          _ = B.card - 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hx]
              simp
    _ = (s - ell) * (s - ell - 1) := by
        rw [Finset.sum_const, hcard]
        simp [smul_eq_mul]

/-- 외곽 간선 마스크: 쌍 목록을 재귀로 인코딩한다. -/
def erdos1011ExtMaskList {s : Nat} [NeZero s] (K : SimpleGraph (Fin s))
    [DecidableRel K.Adj] : List (Nat × Nat) → Nat
  | [] => 0
  | p :: P =>
      (if K.Adj (Fin.ofNat s p.1) (Fin.ofNat s p.2) then 1 else 0) +
        2 * erdos1011ExtMaskList K P

theorem erdos1011_edgesOfMask_cons (p : Nat × Nat)
    (P : List (Nat × Nat)) (m : Nat) :
    erdos1011EdgesOfMask (p :: P) m =
      (if m.testBit 0 then [p] else []) ++
        erdos1011EdgesOfMask P (m >>> 1) := by
  unfold erdos1011EdgesOfMask
  rw [List.length_cons, List.range_succ_eq_map]
  by_cases h0 : m.testBit 0 = true
  · simp only [List.filterMap_cons, List.filterMap_map, h0, ite_true,
      List.getElem?_cons_zero, List.cons_append, List.nil_append]
    congr 1
    refine List.filterMap_congr rfl ?_
    intro i _
    simp only [Function.comp_apply, List.getElem?_cons_succ]
    by_cases hi : m.testBit i.succ = true
    · rw [ite_eq_left hi]
      have : (m >>> 1).testBit i = true := by
        rw [Nat.testBit_shiftRight]
        simpa [Nat.add_comm] using hi
      rw [ite_eq_left this]
    · rw [ite_eq_right hi]
      have : (m >>> 1).testBit i = false := by
        rw [Nat.testBit_shiftRight]
        simpa [Nat.add_comm] using hi
      rw [ite_eq_right (by simp [this])]
  · have h0' : m.testBit 0 = false := by
      simpa using h0
    simp only [List.filterMap_cons, List.filterMap_map, h0',
      List.nil_append]
    refine List.filterMap_congr rfl ?_
    intro i _
    simp only [Function.comp_apply, List.getElem?_cons_succ]
    by_cases hi : m.testBit i.succ = true
    · rw [ite_eq_left hi]
      have : (m >>> 1).testBit i = true := by
        rw [Nat.testBit_shiftRight]
        simpa [Nat.add_comm] using hi
      rw [ite_eq_left this]
    · rw [ite_eq_right hi]
      have : (m >>> 1).testBit i = false := by
        rw [Nat.testBit_shiftRight]
        simpa [Nat.add_comm] using hi
      rw [ite_eq_right (by simp [this])]

theorem erdos1011_extMaskList_lt_pow {s : Nat} [NeZero s]
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj] (P : List (Nat × Nat)) :
    erdos1011ExtMaskList K P < 2 ^ P.length := by
  induction P with
  | nil => norm_num [erdos1011ExtMaskList]
  | cons p P ih =>
    rw [List.length_cons, pow_succ]
    unfold erdos1011ExtMaskList
    split <;> omega

theorem erdos1011_extMaskList_lt {s : Nat} [NeZero s] {K : SimpleGraph (Fin s)}
    [DecidableRel K.Adj] {P : List (Nat × Nat)}
    (hP : P.length ≤ 10) :
    erdos1011ExtMaskList K P < 1024 := by
  have h := erdos1011_extMaskList_lt_pow (K := K) P
  have h2 : 2 ^ P.length ≤ 1024 := by
    calc 2 ^ P.length ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hP
    _ = 1024 := by norm_num
  omega

theorem erdos1011_weight16_extMaskList {s : Nat} [NeZero s]
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    {P : List (Nat × Nat)} (hP : P.length ≤ 10) :
    erdos1011Weight16 (erdos1011ExtMaskList K P) =
      (P.filter fun p =>
        decide (K.Adj (Fin.ofNat s p.1) (Fin.ofNat s p.2))).length := by
  induction P with
  | nil => norm_num [erdos1011ExtMaskList, erdos1011Weight16]
  | cons p P ih =>
    rw [List.length_cons] at hP
    have hlt : erdos1011ExtMaskList K P < 512 := by
      have h := erdos1011_extMaskList_lt_pow (K := K) P
      have h2 : 2 ^ P.length ≤ 512 := by
        calc 2 ^ P.length ≤ 2 ^ 9 :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 512 := by norm_num
      omega
    have hstep : ∀ b m : Nat, b < 2 → m < 512 →
        erdos1011Weight16 (b + 2 * m) = b + erdos1011Weight16 m := by
      intro b m hb hm
      have h0 : ∀ m : Fin 512,
          erdos1011Weight16 (0 + 2 * m.val) =
            0 + erdos1011Weight16 m.val := by
        decide +kernel
      have h1 : ∀ m : Fin 512,
          erdos1011Weight16 (1 + 2 * m.val) =
            1 + erdos1011Weight16 m.val := by
        decide +kernel
      interval_cases b
      · exact h0 ⟨m, hm⟩
      · exact h1 ⟨m, hm⟩
    unfold erdos1011ExtMaskList
    by_cases hadj : K.Adj (Fin.ofNat s p.1) (Fin.ofNat s p.2)
    · rw [ite_eq_left hadj, hstep 1 _ (by norm_num) hlt,
        ih (by omega), List.filter_cons,
        ite_eq_left (decide_eq_true hadj)]
      simp [Nat.add_comm]
    · rw [ite_eq_right hadj, hstep 0 _ (by norm_num) hlt,
        ih (by omega), List.filter_cons,
        ite_eq_right (fun h => hadj (of_decide_eq_true h))]
      simp

/-- 마스크가 선택한 간선은 실제로 K에 있다. -/
theorem erdos1011_adj_of_mem_edgesOfMask_extMaskList {s : Nat} [NeZero s]
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    {P : List (Nat × Nat)}
    (hP : ∀ p ∈ P, p.1 < s ∧ p.2 < s) :
    ∀ p ∈ erdos1011EdgesOfMask P (erdos1011ExtMaskList K P),
      ∀ (h1 : p.1 < s) (h2 : p.2 < s), K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  induction P with
  | nil => intro p hp; simp [erdos1011EdgesOfMask] at hp
  | cons q P ih =>
    intro p hp h1 h2
    have hq := hP q List.mem_cons_self
    have hP' : ∀ p ∈ P, p.1 < s ∧ p.2 < s :=
      fun p hp => hP p (List.mem_cons_of_mem q hp)
    unfold erdos1011ExtMaskList at hp
    rw [erdos1011_edgesOfMask_cons] at hp
    by_cases hadj : K.Adj (Fin.ofNat s q.1) (Fin.ofNat s q.2)
    · rw [ite_eq_left hadj] at hp
      have htest : ((1 + 2 * erdos1011ExtMaskList K P).testBit 0) =
          true := by simp [Nat.testBit_zero]
      rw [ite_eq_left htest] at hp
      have hshift : (1 + 2 * erdos1011ExtMaskList K P) >>> 1 =
          erdos1011ExtMaskList K P := by
        rw [Nat.shiftRight_eq_div_pow]
        omega
      rw [hshift] at hp
      rcases List.mem_append.mp hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        convert hadj using 2 <;>
          first
            | exact (Nat.mod_eq_of_lt h1).symm
            | exact (Nat.mod_eq_of_lt h2).symm
      · exact ih hP' p hp h1 h2
    · rw [ite_eq_right hadj] at hp
      have htest : ¬ ((0 + 2 * erdos1011ExtMaskList K P).testBit 0 =
          true) := by simp [Nat.testBit_zero]
      rw [ite_eq_right htest] at hp
      simp only [List.nil_append] at hp
      have hshift : (0 + 2 * erdos1011ExtMaskList K P) >>> 1 =
          erdos1011ExtMaskList K P := by
        rw [Nat.shiftRight_eq_div_pow]
        omega
      rw [hshift] at hp
      exact ih hP' p hp h1 h2

/- ## coverage 라벨링 bound에서 갈래 bound로 -/

/-- 라벨링 bound(coverage 포함)가 허용량 안에 들면 갈래 bound.
잔여 간선 상한 hemax는 가정으로 받는다. s=9,10은 strict Mantel
(`erdos1011_branchBound_of_labelled_coverage`)에서, s=8은 조밀 잔여
배제(`residual_edges_le_eleven`, EightDenseCatalogue 145모델)에서
도출한다. kernelMantelBudget 8 = 16이라 Mantel로는 e≤11이 안 된다. -/
theorem erdos1011_branchBound_of_labelled_coverage_of_hemax
    {n s q hemax : Nat}
    (hq : (n - s) ^ 2 / 4 + q ≤ (n - 6) ^ 2 / 4 + 5)
    (hhemax : ∀ {H : SimpleGraph (Fin n)} {u v : Fin n}
      [DecidableRel H.Adj],
      Erdos1011.HighExtremal 5 n H → H.Adj u v →
      (Erdos1011.residualSet H u v).ncard = s →
      (H.induce (Erdos1011.residualFinset H u v :
        Set (Fin n))).edgeFinset.card ≤ hemax)
    (h : ∀ {H : SimpleGraph (Fin n)} {u v : Fin n},
      Erdos1011.HighExtremal 5 n H → H.Adj u v →
      (∀ K a b, (K, (a, b)) ∈ Erdos1011.HighExtremalEdgePairs 5 n →
        Erdos1011.degreeSumPair (K, (a, b)) ≤
          Erdos1011.degreeSumPair (H, (u, v))) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideASet H u v) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideBSet H u v) →
      (Erdos1011.residualSet H u v).ncard = s →
      ∀ [DecidableRel H.Adj], ∃ f : Fin s ↪ Fin n,
        Set.range f = Erdos1011.residualSet H u v ∧
        ∀ A B : Finset (Finset (Fin s)),
          (∀ I ∈ A, I.Nonempty ∧
            (H.comap f).IsIndepSet (I : Set (Fin s))) →
          (∀ I ∈ B, I.Nonempty ∧
            (H.comap f).IsIndepSet (I : Set (Fin s))) →
          Erdos1011.DegreeCompatible A B →
          (∀ v : Fin s, ∃ J ∈ B, v ∈ J) →
          (H.comap f).edgeFinset.card ≤ hemax →
          (H.comap f).edgeFinset.card +
            Erdos1011.supportSurplus A B ≤ q) :
    Erdos1011.Five.ResidualBranchBound n s := by
  intro H u v hH huv hD hA hB hs
  classical
  obtain ⟨f, hr, hbound⟩ := h hH huv hD hA hB hs
  have compat := Erdos1011.degreeCompatible_of_degree_sum_max
    hH huv hD hA hB
  obtain ⟨hAi, hBi, hcompat, hsurEq⟩ :=
    Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hcov := erdos1011_pulledB_coverage hH huv f hr
  have heq := erdos1011_comap_card_eq_induce_card f hr
  have hemax' : (H.comap f).edgeFinset.card ≤ hemax := by
    have hle := hhemax hH huv hs
    omega
  have hsum := hbound _ _ hAi hBi hcompat hcov hemax'
  have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
    (e := (H.induce (Erdos1011.residualFinset H u v :
      Set (Fin n))).edgeFinset.card)
    (q := q - (H.induce (Erdos1011.residualFinset H u v :
      Set (Fin n))).edgeFinset.card)
    le_rfl (by rw [hsurEq]; omega)
  rw [hs] at bound
  omega

/-- strict Mantel 예산이 hemax+1이면 갈래 bound (s=9,10용). -/
theorem erdos1011_branchBound_of_labelled_coverage {n s q hemax : Nat}
    (hq : (n - s) ^ 2 / 4 + q ≤ (n - 6) ^ 2 / 4 + 5)
    (hbudget : Erdos1011.kernelMantelBudget s = hemax + 1)
    (h : ∀ {H : SimpleGraph (Fin n)} {u v : Fin n},
      Erdos1011.HighExtremal 5 n H → H.Adj u v →
      (∀ K a b, (K, (a, b)) ∈ Erdos1011.HighExtremalEdgePairs 5 n →
        Erdos1011.degreeSumPair (K, (a, b)) ≤
          Erdos1011.degreeSumPair (H, (u, v))) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideASet H u v) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideBSet H u v) →
      (Erdos1011.residualSet H u v).ncard = s →
      ∀ [DecidableRel H.Adj], ∃ f : Fin s ↪ Fin n,
        Set.range f = Erdos1011.residualSet H u v ∧
        ∀ A B : Finset (Finset (Fin s)),
          (∀ I ∈ A, I.Nonempty ∧
            (H.comap f).IsIndepSet (I : Set (Fin s))) →
          (∀ I ∈ B, I.Nonempty ∧
            (H.comap f).IsIndepSet (I : Set (Fin s))) →
          Erdos1011.DegreeCompatible A B →
          (∀ v : Fin s, ∃ J ∈ B, v ∈ J) →
          (H.comap f).edgeFinset.card ≤ hemax →
          (H.comap f).edgeFinset.card +
            Erdos1011.supportSurplus A B ≤ q) :
    Erdos1011.Five.ResidualBranchBound n s :=
  erdos1011_branchBound_of_labelled_coverage_of_hemax hq
    (fun {H u v} _ hH huv hs => by
      have hlt := Erdos1011.strict_residual_edge_bound hH.1 huv hs
      rw [hbudget] at hlt
      omega)
    h

theorem erdos1011_count_cand8_general {K : SimpleGraph (Fin 8)}
    [DecidableRel K.Adj] (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    :
    ((List.range 18).filter (erdos1011Cand8 K)).length + 5 =
      K.edgeFinset.card := by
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
      (if K.Adj p.1 p.2 then 1 else 0)) =
      2 * K.edgeFinset.card := by
    have h := SimpleGraph.two_mul_card_edgeFinset (G := K)
    rw [Finset.card_filter] at h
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

/-- 인코딩 마스크가 선택한 후보 간선은 실제로 K에 있다. -/
theorem erdos1011_adj_of_mem_extraEdges8_encode
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj] :
    ∀ p ∈ erdos1011ExtraEdges8 (erdos1011Encode8 K),
      ∀ (h1 : p.1 < 8) (h2 : p.2 < 8), K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  intro p hp h1 h2
  unfold erdos1011ExtraEdges8 at hp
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

/- ## s=8 라벨링 bound (≤42, n=44,45 공통) -/

theorem erdos1011_eight_labelled_le_42 {ell : Nat}
    (hell : ell = 5 ∨ ell = 7)
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 8 ell ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 8, ∃ J ∈ B, v ∈ J)
    (he11 : K.edgeFinset.card ≤ 11) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 42 := by
  classical
  rcases hell with rfl | rfl
  · by_cases he9 : K.edgeFinset.card ≤ 9
    · have hsur := erdos1011_surplus_le_U8L5 hcyc hA hB hcompat hcov
        (E := []) (fun p hp => by simp at hp) (by decide)
      omega
    · by_cases he10 : K.edgeFinset.card = 10
      · -- 추가 간선 5개, q=32 hit 검사
        set e := erdos1011Encode8 K with he_def
        have hpop : erdos1011Popcount18 e = 5 := by
          have h1 : erdos1011Popcount18 e =
              ((List.range 18).filter fun k => e.testBit k).length :=
            erdos1011_popcount8_eq_length_filter
              (erdos1011_encode8_lt K)
          have h2 : ((List.range 18).filter fun k => e.testBit k) =
              (List.range 18).filter (erdos1011Cand8 K) := by
            apply List.filter_congr
            intro k hk
            rw [List.mem_range] at hk
            exact erdos1011_testBit_encode8 hk
          rw [h1, h2]
          have hcount := erdos1011_count_cand8_general htri hcyc
          omega
        have hsur := erdos1011_surplus_le_U8L5Q32 hcyc hA hB hcompat
          hcov (E := erdos1011EdgesOfMask erdos1011ExtPairsU8L5Q32 e)
          (fun p hp h1 h2 => by
            apply erdos1011_adj_of_mem_extraEdges8_encode p _ h1 h2
            unfold erdos1011EdgesOfMask erdos1011ExtPairsU8L5Q32 at hp
            unfold erdos1011ExtraEdges8 erdos1011Possible8
            exact hp)
          (erdos1011_hitU8L5Q32_mask (erdos1011_encode8_lt K) hpop
            (erdos1011_triangleFree8_encode htri hcyc))
        omega
      · -- 간선 11개, 유효 모델, q=31 두 가격표
        have he11' : K.edgeFinset.card = 11 := by omega
        obtain ⟨e, he, hvalid, hedges⟩ :=
          erdos1011_encode8_spec htri hcyc he11'
        have hE : ∀ p ∈ erdos1011EdgesOfMask erdos1011Possible8 e,
            ∀ (h1 : p.1 < 8) (h2 : p.2 < 8),
            K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
          intro p hp h1 h2
          apply hedges p _ h1 h2
          rw [List.mem_append]
          right
          unfold erdos1011EdgesOfMask erdos1011Possible8 at hp
          unfold erdos1011ExtraEdges8 erdos1011Possible8
          exact hp
        rcases erdos1011_q31_hit he hvalid with hhit | hhit
        · have hsur := erdos1011_surplus_le_U8L5Q31A hcyc hA hB
            hcompat hcov hE hhit
          omega
        · have hsur := erdos1011_surplus_le_U8L5Q31B hcyc hA hB
            hcompat hcov hE hhit
          omega
  · have hsur := erdos1011_surplus_le_U8L7 hcyc hA hB hcompat hcov
      (E := []) (fun p hp => by simp at hp) (by decide)
    omega

/- ## s=9 라벨링 bound (≤60, n=44,45 공통) -/

theorem erdos1011_nine_labelled_le_60 {ell : Nat}
    (hell : ell = 5 ∨ ell = 7 ∨ ell = 9)
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 9 ell ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    (he19 : K.edgeFinset.card ≤ 19) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 60 := by
  classical
  have capAB : ∀ {α : Nat},
      (∀ J : Finset (Fin 9), K.IsIndepSet (J : Set (Fin 9)) →
        J.card ≤ α) →
      ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B → I.card ≤ α := by
    intro α cap I hI
    rcases hI with hI | hI
    · exact cap I (hA I hI).2
    · exact cap I (hB I hI).2
  have hneAB : ∀ I : Finset (Fin 9), I ∈ A ∨ I ∈ B →
      I.Nonempty := by
    intro I hI
    rcases hI with hI | hI
    · exact (hA I hI).1
    · exact (hB I hI).1
  rcases hell with rfl | rfl | rfl
  · have he17 : K.edgeFinset.card ≤ 17 := by
      have h := Erdos1011.edges_of_pentagon (s := 9) (by norm_num)
        (by norm_num) htri hcyc
      omega
    rcases erdos1011_ext_edge_or_edges_le (by norm_num) (by norm_num)
        htri hcyc with ⟨x, y, hx, hxy, hadj⟩ | ⟨_, he13⟩
    · by_cases he16 : K.edgeFinset.card ≤ 16
      · have hsur := erdos1011_surplus_le_U9L5Ext hcyc hA hB hcompat
          hcov (E := [(x.val, y.val)])
          (fun p hp h1 h2 => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst hp
            simpa using hadj)
          (erdos1011_hitU9L5Ext_pair x y hx hxy)
        omega
      · -- 간선 17개: cap≤4
        rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
            (by norm_num) (by norm_num) K htri hcyc with cap | he
        · have hsur := erdos1011_surplus_le_42_of_cap4_9 hcompat hcov hneAB
            (capAB (fun J hJ => by have := cap J hJ; omega))
          omega
        · norm_num at he
          omega
    · have hsur := erdos1011_surplus_le_U9L5 hcyc hA hB hcompat hcov
        (E := []) (fun p hp => by simp at hp) (by decide)
      norm_num at he13
      omega
  · rcases erdos1011_ext_edge_or_edges_le (by norm_num) (by norm_num)
        htri hcyc with ⟨x, y, hx, hxy, hadj⟩ | ⟨_, he16⟩
    · have hsur := erdos1011_surplus_le_U9L7Ext hcyc hA hB hcompat
        hcov (E := [(x.val, y.val)])
        (fun p hp h1 h2 => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          simpa using hadj)
        (erdos1011_hitU9L7Ext_pair x y hx hxy)
      omega
    · have hsur := erdos1011_surplus_le_U9L7 hcyc hA hB hcompat hcov
        (E := []) (fun p hp => by simp at hp) (by decide)
      norm_num at he16
      omega
  · have hsur := erdos1011_surplus_le_U9L9 hcyc hA hB hcompat hcov
      (E := []) (fun p hp => by simp at hp) (by decide)
    omega

/- ## s=10 외곽 간선 수와 순서쌍 수 -/

theorem erdos1011_length_filter_eq_sum {α : Type} (l : List α)
    (p : α → Bool) :
    (l.filter p).length =
      (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a = true <;> simp [ha, ih, Nat.add_comm]

theorem erdos1011_adjPairCount_ext10_eq
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj] :
    Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices (show 5 ≤ 10 by norm_num))ᶜ
        (Erdos1011.Extension.cycleVertices (show 5 ≤ 10 by norm_num))ᶜ =
      2 * (erdos1011ExtPairsU10L5Ext3.filter fun p =>
        decide (K.Adj (Fin.ofNat 10 p.1) (Fin.ofNat 10 p.2))).length := by
  have hB : (Erdos1011.Extension.cycleVertices
        (show 5 ≤ 10 by norm_num))ᶜ =
      ({5, 6, 7, 8, 9} : Finset (Fin 10)) := by
    ext x
    fin_cases x <;>
      simp [erdos1011_mem_cycleVertices_iff]
  rw [hB, erdos1011_length_filter_eq_sum]
  unfold Erdos1011.adjPairCount erdos1011ExtPairsU10L5Ext3
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hsymm : ∀ x y : Fin 10,
      (if K.Adj x y then (1 : Nat) else 0) =
        if K.Adj y x then 1 else 0 := by
    intro x y
    by_cases h : K.Adj x y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  have hdiag : ∀ x : Fin 10,
      (if K.Adj x x then (1 : Nat) else 0) = 0 :=
    fun x => ite_eq_right (fun h => K.ne_of_adj h rfl)
  simp only [hdiag, hsymm 6 5, hsymm 7 5, hsymm 7 6, hsymm 8 5,
    hsymm 8 6, hsymm 8 7, hsymm 9 5, hsymm 9 6, hsymm 9 7,
    hsymm 9 8]
  norm_num [Fin.ofNat]
  omega

/-- 간선이 많으면 외곽 간선도 많다 (ℓ=5). -/
theorem erdos1011_ext_weight_ge_of_edges_ge
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K) {k : Nat}
    (he : 16 + k ≤ K.edgeFinset.card) :
    k + 1 ≤ erdos1011Weight16
      (erdos1011ExtMaskList K erdos1011ExtPairsU10L5Ext3) := by
  by_contra hlt
  push_neg at hlt
  have hweight : erdos1011Weight16
        (erdos1011ExtMaskList K erdos1011ExtPairsU10L5Ext3) =
      (erdos1011ExtPairsU10L5Ext3.filter fun p =>
        decide (K.Adj (Fin.ofNat 10 p.1) (Fin.ofNat 10 p.2))).length :=
    erdos1011_weight16_extMaskList (K := K)
      (P := erdos1011ExtPairsU10L5Ext3) (by decide)
  have hadj : Erdos1011.adjPairCount K
        (Erdos1011.Extension.cycleVertices (show 5 ≤ 10 by norm_num))ᶜ
        (Erdos1011.Extension.cycleVertices (show 5 ≤ 10 by norm_num))ᶜ ≤
      2 * k := by
    rw [erdos1011_adjPairCount_ext10_eq, ← hweight]
    omega
  have h := Erdos1011.Extension.edges_from_cycle_incidence
    (by norm_num) (by norm_num) K htri hcyc (k := k) hadj
  norm_num at h
  omega

/- ## s=10 라벨링 bound -/

/-- n=44, s=10에서 남는 세 하위경우. 완성으로 인용 금지. -/
def Erdos1011TenHard44 : Prop :=
  (∀ {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
      {A B : Finset (Finset (Fin 10))},
      K.CliqueFree 3 → Erdos1011.cycleGraph 10 7 ≤ K →
      (∀ x y : Fin 10, 7 ≤ x.val → x.val < y.val → ¬K.Adj x y) →
      K.edgeFinset.card = 19 →
      (∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      (∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      Erdos1011.DegreeCompatible A B →
      (∀ v : Fin 10, ∃ J ∈ B, v ∈ J) →
      Erdos1011.supportSurplus A B ≤ 58) ∧
  (∀ {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
      {A B : Finset (Finset (Fin 10))},
      K.CliqueFree 3 → Erdos1011.cycleGraph 10 5 ≤ K →
      (∀ x y : Fin 10, 5 ≤ x.val → x.val < y.val → ¬K.Adj x y) →
      K.edgeFinset.card = 15 →
      (∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      (∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      Erdos1011.DegreeCompatible A B →
      (∀ v : Fin 10, ∃ J ∈ B, v ∈ J) →
      Erdos1011.supportSurplus A B ≤ 62) ∧
  (∀ {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
      {A B : Finset (Finset (Fin 10))},
      K.CliqueFree 3 → Erdos1011.cycleGraph 10 5 ≤ K →
      (∀ J : Finset (Fin 10), K.IsIndepSet (J : Set (Fin 10)) →
        J.card ≤ 5) →
      K.edgeFinset.card = 20 →
      (∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      (∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10))) →
      Erdos1011.DegreeCompatible A B →
      (∀ v : Fin 10, ∃ J ∈ B, v ∈ J) →
      Erdos1011.supportSurplus A B ≤ 57)

theorem erdos1011_ten_labelled_le {allow : Nat}
    (hallow : allow = 79 ∨ allow = 77)
    (hard : allow = 77 → Erdos1011TenHard44)
    {ell : Nat} (hell : ell = 5 ∨ ell = 7 ∨ ell = 9)
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 10 ell ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    (he24 : K.edgeFinset.card ≤ 24) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ allow := by
  classical
  have capAB : ∀ {α : Nat},
      (∀ J : Finset (Fin 10), K.IsIndepSet (J : Set (Fin 10)) →
        J.card ≤ α) →
      ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ α := by
    intro α cap I hI
    rcases hI with hI | hI
    · exact cap I (hA I hI).2
    · exact cap I (hB I hI).2
  have hneAB : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B →
      I.Nonempty := by
    intro I hI
    rcases hI with hI | hI
    · exact (hA I hI).1
    · exact (hB I hI).1
  have hEpair : ∀ {x y : Fin 10}, K.Adj x y →
      ∀ p ∈ [(x.val, y.val)], ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
        K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
    intro x y hadj p hp h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simpa using hadj
  rcases hell with rfl | rfl | rfl
  · -- ℓ=5
    have he21 : K.edgeFinset.card ≤ 21 := by
      have h := Erdos1011.edges_of_pentagon (s := 10) (by norm_num)
        (by norm_num) htri hcyc
      omega
    rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | he19
    · -- cap≤5, refined q=58
      by_cases he19' : K.edgeFinset.card ≤ 19
      · have hsur := erdos1011_surplus_le_58_of_cap5_10 hcompat hcov hneAB
          (capAB (fun J hJ => by have := cap J hJ; omega))
        rcases hallow with rfl | rfl <;> omega
      · by_cases he20 : K.edgeFinset.card = 20
        · rcases hallow with rfl | rfl
          · have hsur := erdos1011_surplus_le_58_of_cap5_10 hcompat
              hcov hneAB (capAB (fun J hJ => by have := cap J hJ; omega))
            omega
          · have hsur := (hard rfl).2.2 htri hcyc
              (fun J hJ => by have := cap J hJ; omega) he20
              hA hB hcompat hcov
            omega
        · -- 간선 21개: 외곽 간선 6개 이상, q=56
          have he21' : K.edgeFinset.card = 21 := by omega
          have hweight := erdos1011_ext_weight_ge_of_edges_ge
            htri hcyc (k := 5) (by omega)
          have hsur := erdos1011_surplus_le_U10L5Ext6 hcyc hA hB
            hcompat hcov
            (E := erdos1011EdgesOfMask erdos1011ExtPairsU10L5Ext6
              (erdos1011ExtMaskList K erdos1011ExtPairsU10L5Ext3))
            (erdos1011_adj_of_mem_edgesOfMask_extMaskList (by decide))
            (erdos1011_hitU10L5Ext6_mask
              (erdos1011_extMaskList_lt (by decide)) hweight)
          rcases hallow with rfl | rfl <;> omega
    · -- 간선 ≤19
      norm_num at he19
      rcases erdos1011_ext_edge_or_edges_le (by norm_num)
          (by norm_num) htri hcyc with ⟨x, y, hx, hxy, hadj⟩ | ⟨hedgeless, he15⟩
      · by_cases he17 : K.edgeFinset.card ≤ 17
        · have hsur := erdos1011_surplus_le_U10L5Ext hcyc hA hB
            hcompat hcov (hEpair hadj)
            (erdos1011_hitU10L5Ext_pair x y hx hxy)
          rcases hallow with rfl | rfl <;> omega
        · by_cases he18 : K.edgeFinset.card = 18
          · have hweight := erdos1011_ext_weight_ge_of_edges_ge
              htri hcyc (k := 2) (by omega)
            have hsur := erdos1011_surplus_le_U10L5Ext3 hcyc hA hB
              hcompat hcov
              (E := erdos1011EdgesOfMask erdos1011ExtPairsU10L5Ext3
                (erdos1011ExtMaskList K erdos1011ExtPairsU10L5Ext3))
              (erdos1011_adj_of_mem_edgesOfMask_extMaskList (by decide))
              (erdos1011_hitU10L5Ext3_mask
                (erdos1011_extMaskList_lt (by decide)) hweight)
            rcases hallow with rfl | rfl <;> omega
          · -- 간선 19개: 외곽 간선 4개 이상, q=58
            have hweight := erdos1011_ext_weight_ge_of_edges_ge
              htri hcyc (k := 3) (by omega)
            have hsur := erdos1011_surplus_le_U10L5Ext4 hcyc hA hB
              hcompat hcov
              (E := erdos1011EdgesOfMask erdos1011ExtPairsU10L5Ext4
                (erdos1011ExtMaskList K erdos1011ExtPairsU10L5Ext3))
              (erdos1011_adj_of_mem_edgesOfMask_extMaskList (by decide))
              (erdos1011_hitU10L5Ext4_mask
                (erdos1011_extMaskList_lt (by decide)) hweight)
            rcases hallow with rfl | rfl <;> omega
      · -- 외곽 무간선, 간선 ≤15, universe q=63
        norm_num at he15
        by_cases he14 : K.edgeFinset.card ≤ 14
        · have hsur := erdos1011_surplus_le_U10L5 hcyc hA hB hcompat
            hcov (E := []) (fun p hp => by simp at hp) (by decide)
          rcases hallow with rfl | rfl <;> omega
        · rcases hallow with rfl | rfl
          · have hsur := erdos1011_surplus_le_U10L5 hcyc hA hB
              hcompat hcov (E := []) (fun p hp => by simp at hp)
              (by decide)
            omega
          · have hsur := (hard rfl).2.1 htri hcyc
              hedgeless (by omega) hA hB hcompat hcov
            omega
  · -- ℓ=7
    rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | he21
    · -- cap≤4, refined q=54. 간선 ≤22 (외곽 간선 ≤3)
      have he22 : K.edgeFinset.card ≤ 22 := by
        have hadj := erdos1011_adjPairCount_compl_le
          (s := 10) (ell := 7) (by norm_num) (K := K)
        have h := Erdos1011.Extension.edges_from_cycle_incidence
          (by norm_num) (by norm_num) K htri hcyc (k := 3)
          (by norm_num at hadj ⊢; omega)
        norm_num at h
        omega
      have hsur := erdos1011_surplus_le_54_of_cap4_10 hcompat hcov hneAB
        (capAB (fun J hJ => by have := cap J hJ; omega))
      rcases hallow with rfl | rfl <;> omega
    · norm_num at he21
      rcases erdos1011_ext_edge_or_edges_le (by norm_num)
          (by norm_num) htri hcyc with ⟨x, y, hx, hxy, hadj⟩ | ⟨hedgeless, he19⟩
      · have hsur := erdos1011_surplus_le_U10L7Ext hcyc hA hB
          hcompat hcov (hEpair hadj)
          (erdos1011_hitU10L7Ext_pair x y hx hxy)
        rcases hallow with rfl | rfl <;> omega
      · norm_num at he19
        by_cases he18 : K.edgeFinset.card ≤ 18
        · have hsur := erdos1011_surplus_le_U10L7 hcyc hA hB hcompat
            hcov (E := []) (fun p hp => by simp at hp) (by decide)
          rcases hallow with rfl | rfl <;> omega
        · rcases hallow with rfl | rfl
          · have hsur := erdos1011_surplus_le_U10L7 hcyc hA hB
              hcompat hcov (E := []) (fun p hp => by simp at hp)
              (by decide)
            omega
          · have hsur := (hard rfl).1 htri hcyc
              hedgeless (by omega) hA hB hcompat hcov
            omega
  · -- ℓ=9: 간선 ≤22 (incidence bound 9·4/2+4=22), universe q=55.
    -- 22+55=77이라 n=44 허용량에도 든다.
    have he22 : K.edgeFinset.card ≤ 22 := by
      have hadj := erdos1011_adjPairCount_compl_le
        (s := 10) (ell := 9) (by norm_num) (K := K)
      have h := Erdos1011.Extension.edges_from_cycle_incidence
        (by norm_num) (by norm_num) K htri hcyc (k := 0)
        (by norm_num at hadj ⊢; omega)
      exact h
    have hsur := erdos1011_surplus_le_U10L9 hcyc hA hB hcompat hcov
      (E := []) (fun p hp => by simp at hp) (by decide)
    rcases hallow with rfl | rfl <;> omega

/- ## 갈래 bound와 exact 정리 -/

theorem erdos1011_eight_branch_45 :
    Erdos1011.Five.ResidualBranchBound 45 8 := by
  apply erdos1011_branchBound_of_labelled_coverage_of_hemax (q := 42)
    (hemax := 11) (by decide)
  · -- 잔여 간선 ≤11: 조밀 잔여는 명시적 3-채색으로 배제
    intro H u v _inst hH huv hs
    have shape : Erdos1011.Extension.EightModels.PentagonShape := by
      intro K _ ht hc
      exact Erdos1011.Extension.EightModels.small_or_core_of_pentagon
        K ht hc
    exact Erdos1011.Extension.EightModels.residual_edges_le_eleven
      shape hH.1 huv hs
  · intro H u v hH huv _hD _hA _hB hs _inst
    obtain ⟨ell, hlo, hhi, hodd, f, hr, hcycle⟩ :=
      Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
    obtain ⟨a, ha⟩ := hodd
    refine ⟨f, hr, fun A B hAi hBi hDC hcov he11 => ?_⟩
    exact erdos1011_eight_labelled_le_42 (by omega)
      (hH.1.1.comap (Embedding.comap f H).isContained)
      (fun x y h => hcycle h) hAi hBi hDC hcov he11

theorem erdos1011_eight_branch_44 :
    Erdos1011.Five.ResidualBranchBound 44 8 := by
  apply erdos1011_branchBound_of_labelled_coverage_of_hemax (q := 42)
    (hemax := 11) (by decide)
  · -- 잔여 간선 ≤11: 조밀 잔여는 명시적 3-채색으로 배제
    intro H u v _inst hH huv hs
    have shape : Erdos1011.Extension.EightModels.PentagonShape := by
      intro K _ ht hc
      exact Erdos1011.Extension.EightModels.small_or_core_of_pentagon
        K ht hc
    exact Erdos1011.Extension.EightModels.residual_edges_le_eleven
      shape hH.1 huv hs
  · intro H u v hH huv _hD _hA _hB hs _inst
    obtain ⟨ell, hlo, hhi, hodd, f, hr, hcycle⟩ :=
      Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
    obtain ⟨a, ha⟩ := hodd
    refine ⟨f, hr, fun A B hAi hBi hDC hcov he11 => ?_⟩
    exact erdos1011_eight_labelled_le_42 (by omega)
      (hH.1.1.comap (Embedding.comap f H).isContained)
      (fun x y h => hcycle h) hAi hBi hDC hcov he11

theorem erdos1011_nine_branch_45 :
    Erdos1011.Five.ResidualBranchBound 45 9 := by
  apply erdos1011_branchBound_of_labelled_coverage (q := 60)
    (hemax := 19) (by decide) (by decide)
  intro H u v hH huv _hD _hA _hB hs _inst
  obtain ⟨ell, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  obtain ⟨a, ha⟩ := hodd
  refine ⟨f, hr, fun A B hAi hBi hDC hcov he19 => ?_⟩
  exact erdos1011_nine_labelled_le_60 (by omega)
    (hH.1.1.comap (Embedding.comap f H).isContained)
    (fun x y h => hcycle h) hAi hBi hDC hcov he19

theorem erdos1011_nine_branch_44 :
    Erdos1011.Five.ResidualBranchBound 44 9 := by
  apply erdos1011_branchBound_of_labelled_coverage (q := 60)
    (hemax := 19) (by decide) (by decide)
  intro H u v hH huv _hD _hA _hB hs _inst
  obtain ⟨ell, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  obtain ⟨a, ha⟩ := hodd
  refine ⟨f, hr, fun A B hAi hBi hDC hcov he19 => ?_⟩
  exact erdos1011_nine_labelled_le_60 (by omega)
    (hH.1.1.comap (Embedding.comap f H).isContained)
    (fun x y h => hcycle h) hAi hBi hDC hcov he19

theorem erdos1011_ten_branch_45 :
    Erdos1011.Five.ResidualBranchBound 45 10 := by
  apply erdos1011_branchBound_of_labelled_coverage (q := 79)
    (hemax := 24) (by decide) (by decide)
  intro H u v hH huv _hD _hA _hB hs _inst
  obtain ⟨ell, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  obtain ⟨a, ha⟩ := hodd
  refine ⟨f, hr, fun A B hAi hBi hDC hcov he24 => ?_⟩
  exact erdos1011_ten_labelled_le (Or.inl rfl) (fun h => by omega)
    (by omega)
    (hH.1.1.comap (Embedding.comap f H).isContained)
    (fun x y h => hcycle h) hAi hBi hDC hcov he24

/-- n=44, s=10 갈래는 세 하위경우 가정에 조건부이다.
완성으로 인용 금지. -/
theorem erdos1011_ten_branch_44_of_hard
    (hard : Erdos1011TenHard44) :
    Erdos1011.Five.ResidualBranchBound 44 10 := by
  apply erdos1011_branchBound_of_labelled_coverage (q := 77)
    (hemax := 24) (by decide) (by decide)
  intro H u v hH huv _hD _hA _hB hs _inst
  obtain ⟨ell, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  obtain ⟨a, ha⟩ := hodd
  refine ⟨f, hr, fun A B hAi hBi hDC hcov he24 => ?_⟩
  exact erdos1011_ten_labelled_le (Or.inr rfl) (fun _ => hard)
    (by omega)
    (hH.1.1.comap (Embedding.comap f H).isContained)
    (fun x y h => hcycle h) hAi hBi hDC hcov he24

/-- n=45 exact threshold, 가정 없이 성립한다. -/
theorem erdos1011_exact_45 :
    IsLeast (Erdos1011.thresholds 5 45) ((45 - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_40_46_of_branches_8_9_10
    (by norm_num) (by norm_num)
    erdos1011_eight_branch_45 erdos1011_nine_branch_45
    erdos1011_ten_branch_45

/-- n=44 exact threshold는 세 하위경우 가정에 조건부이다.
완성으로 인용 금지. -/
theorem erdos1011_exact_44_of_hard (hard : Erdos1011TenHard44) :
    IsLeast (Erdos1011.thresholds 5 44) ((44 - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_40_46_of_branches_8_9_10
    (by norm_num) (by norm_num)
    erdos1011_eight_branch_44 erdos1011_nine_branch_44
    (erdos1011_ten_branch_44_of_hard hard)

#print axioms erdos1011_eight_labelled_le_42
#print axioms erdos1011_nine_labelled_le_60
#print axioms erdos1011_ten_labelled_le
#print axioms erdos1011_exact_45
#print axioms erdos1011_exact_44_of_hard
