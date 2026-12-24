import ProofLab.Erdos1011RainbowSlack
import ProofLab.Erdos1011ModelJunction
import RainbowPull
import CycleExteriorTwo

/-! Erdős #1011 배정 접합 (2026-12-20).

가격 다리(Erdos1011PriceBridge) + rainbow slack
(Erdos1011RainbowSlack) + 모델 접합(Erdos1011ModelJunction)을
조립 골격(Erdos1011Exact4046의 exact_40_46_of_branches_8_9_10)에
연결해 가정을 줄인다.

1. 마스크 rainbow 가격 다리: 행 인증서의 slack 하한 t(R)을
   exact cover 최소값 min|F|(R)로 잡은 형태. 실제 족 B의
   coverage + rainbow 조건만으로 slack 가정이 채워진다.
2. 실제 배정 도출: 극단 그래프 H의 pulled support 족 B는
   coverage(간선-극대성에서 공통 이웃)와 rainbow(vendored
   rich_pull_B)를 실제로 만족한다. 임의의 부분족에는 성립하지
   않으므로, 갈래 bound는 ∀ A B 형태의 라벨링 bound가 아니라
   pulled 족 자체에 배정하는 형태로 증명한다
   (`erdos1011_branchBound_of_mask_rainbow`).
3. s=9, n=46 갈래 discharge: ℓ=5 간선 ≤15는 모델 가격 검사
   q=48, 간선 16은 외곽 이분법(α≤5, 이항 가격 47), 간선 17은
   외곽 이분법2(α≤4, 이항 가격 43), ℓ=7,9는 외곽 이분법 +
   이항 가격 + Mantel. 전부 합 ≤63=허용량.
   따라서 n=46은 s=10 갈래만 남는다
   (`erdos1011_assignment_exact_46_of_branch_10`).
4. n=40..46 일반형에서도 s=8,9 가정은 n<46인 경우에만 필요하다.

남은 것: s=10 비별모양(α=6, 간선 19) 경우와 n=40..45 인증서.
상한 정리 자체는 아직 미완이다.
-/

open SimpleGraph

/- ## 마스크 rainbow 가격 다리 -/

/-- rainbow slack 형태의 마스크 가격 보조정리: B가 전체를 덮고
cols의 모든 채색에 rainbow B 원소가 있으며, 타이트 합집합
마스크 r마다 행 값이 2(q + min|F|(decode r)) + 1 이하이면
surplus ≤ q. min|F|는 decode 족 universe에 대한 exact cover
최소값이다. -/
theorem erdos1011_supportSurplus_le_of_mask_rows_rainbow {s q : Nat}
    {u : List Nat} {A B : Finset (Finset (Fin s))}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hA : A ⊆ erdos1011DecodeFamily s u.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily s u.toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (cols : Finset (Fin s → Fin 3))
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hrainbow : ∀ c ∈ cols, ∃ J ∈ B, Erdos1011Rainbow c J)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b ≤
        2 * (q + erdos1011MinRainbowCover
          (erdos1011DecodeFamily s u.toFinset) (erdos1011Decode s r)
          (erdos1011CriticalColourings
            (erdos1011DecodeFamily s u.toFinset)
            (erdos1011Decode s r) cols)) + 1) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply erdos1011_supportSurplus_le_of_mask_rows_slack hnodup hu hw
    hA hB hcompat
    (fun R => erdos1011MinRainbowCover
      (erdos1011DecodeFamily s u.toFinset) R
      (erdos1011CriticalColourings
        (erdos1011DecodeFamily s u.toFinset) R cols))
  · intro P _ hdom _
    apply erdos1011_minRainbowCover_le_slack hdom hB le_rfl hcov
    · intro c hc
      exact (erdos1011_mem_criticalColourings.mp hc).2
    · intro c hc
      exact hrainbow c (erdos1011_mem_criticalColourings.mp hc).1
  · exact hcert

/- ## 실제 pulled 족의 coverage + rainbow -/

/-- coverage: pulled B 족은 잔여 정점 전체를 덮는다.
잔여 정점 x는 u와 비인접이므로 간선-극대성에서 공통 이웃 y가
있고, y는 B쪽 정점이라 그 잔여 이웃집합이 B 원소이며 x를 담는다. -/
theorem erdos1011_assignment_pulledB_coverage {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : Erdos1011.HighExtremal 5 n H) (huv : H.Adj u v)
    (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v) :
    ∀ i : Fin s, ∃ J ∈ Erdos1011.kernelPullSupportFamilyEmbedding f
        (Erdos1011.supportFamilyB H u v), i ∈ J := by
  classical
  intro i
  have hxres : f i ∈ Erdos1011.residualSet H u v := by
    rw [← hr]
    exact ⟨i, rfl⟩
  obtain ⟨hxu, hxv, hnotu, hnotv⟩ := hxres
  have hmax := Erdos1011.edge_maximal_of_edgeCount_max hH.1 hH.2
  obtain ⟨y, hyu, hyx⟩ := Erdos1011.common_neighbor_of_edge_maximal hmax
    (x := u) (y := f i) (fun h => hxu h.symm) hnotu
  have hyv : y ≠ v := fun h => hnotv (h ▸ hyx.symm)
  have hyB : y ∈ Erdos1011.edgeSideBSet H u v :=
    Erdos1011.mem_edgeSideBSet_iff.mpr ⟨hyu, hyv⟩
  have hxmem : f i ∈ Erdos1011.residualType H u v y :=
    ⟨hyx.symm, ⟨hxu, hxv, hnotu, hnotv⟩⟩
  have hS : Erdos1011.residualTypeFinset H u v y ∈
      Erdos1011.supportFamilyB H u v :=
    Erdos1011.mem_supportFamilyB_iff.mpr
      ⟨y, Erdos1011.mem_nonemptyBTypeVertices_iff.mpr
        ⟨hyB, ⟨f i, hxmem⟩⟩, rfl⟩
  refine ⟨(Erdos1011.residualTypeFinset H u v y).preimage f
      f.injective.injOn,
    Finset.mem_image.mpr ⟨_, hS, rfl⟩, ?_⟩
  rw [Finset.mem_preimage, Erdos1011.mem_residualTypeFinset_iff]
  exact hxmem

/-- rainbow: cols의 proper 3-채색마다 pulled B 족에 rainbow
원소가 있다 (vendored rich_pull_B의 함수 형태). -/
theorem erdos1011_assignment_pulledB_rainbow {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : Erdos1011.HighExtremal 5 n H) (huv : H.Adj u v)
    (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v)
    (cols : Finset (Fin s → Fin 3))
    (hproper : ∀ c ∈ cols, ∀ i j, (H.comap f).Adj i j → c i ≠ c j) :
    ∀ c ∈ cols, ∃ J ∈ Erdos1011.kernelPullSupportFamilyEmbedding f
        (Erdos1011.supportFamilyB H u v), Erdos1011Rainbow c J := by
  intro c hc
  obtain ⟨J, hJ, hrain⟩ := Erdos1011.Extension.rich_pull_B hH.1 huv f hr
    (H.comap f) (fun i j => Iff.rfl)
    (Coloring.mk c (fun {i j} hij => hproper c hc i j hij))
  exact ⟨J, hJ, hrain⟩

/- ## 배정 접합: 마스크 rainbow 인증서에서 갈래 bound로 -/

/-- 배정 접합 갈래 bound. 각 극단 대표원마다 라벨링 f, 모델
마스크 목록 u, proper 채색 목록 cols와 행 인증서를 주면 갈래
bound가 된다. coverage/rainbow는 가정이 아니라 실제 pulled
족에서 도출되므로, 인증서는 행 검사와 pulled 족의 decode
포함만으로 충분하다. -/
theorem erdos1011_branchBound_of_mask_rainbow {n s q allowance : Nat}
    (hq : (n - s) ^ 2 / 4 + allowance ≤ (n - 6) ^ 2 / 4 + 5)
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
        ∃ (u_mask : List Nat) (cols : Finset (Fin s → Fin 3)),
          u_mask.Nodup ∧ (∀ i ∈ u_mask, i < 2 ^ s) ∧
          (∀ m, m < 2 ^ s →
            erdos1011Weight16 m = (erdos1011Decode s m).card) ∧
          (∀ c ∈ cols, ∀ i j, (H.comap f).Adj i j → c i ≠ c j) ∧
          Erdos1011.kernelPullSupportFamilyEmbedding f
              (Erdos1011.supportFamilyA H u v) ⊆
            erdos1011DecodeFamily s u_mask.toFinset ∧
          Erdos1011.kernelPullSupportFamilyEmbedding f
              (Erdos1011.supportFamilyB H u v) ⊆
            erdos1011DecodeFamily s u_mask.toFinset ∧
          (∀ r j, r < 2 ^ s → j ∈ u_mask → j &&& r = j →
            ∃ a b, erdos1011Row u_mask r j a b ≤
              2 * (q + erdos1011MinRainbowCover
                (erdos1011DecodeFamily s u_mask.toFinset)
                (erdos1011Decode s r)
                (erdos1011CriticalColourings
                  (erdos1011DecodeFamily s u_mask.toFinset)
                  (erdos1011Decode s r) cols)) + 1) ∧
          (H.comap f).edgeFinset.card + q ≤ allowance) :
    Erdos1011.Five.ResidualBranchBound n s := by
  intro H u v hH huv hD hA hB hs
  classical
  obtain ⟨f, hr, u_mask, cols, hnodup, hu, hw, hproper, hsubA, hsubB,
    hcert, hedge⟩ := h hH huv hD hA hB hs
  have compat := Erdos1011.degreeCompatible_of_degree_sum_max
    hH huv hD hA hB
  obtain ⟨_indA, _indB, hcompat, hsurpeq⟩ :=
    Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hsurp : Erdos1011.supportSurplus
        (Erdos1011.supportFamilyA H u v)
        (Erdos1011.supportFamilyB H u v) ≤ q := by
    rw [hsurpeq]
    exact erdos1011_supportSurplus_le_of_mask_rows_rainbow hnodup hu hw
      hsubA hsubB hcompat cols
      (erdos1011_assignment_pulledB_coverage hH huv f hr)
      (erdos1011_assignment_pulledB_rainbow hH huv f hr cols hproper) hcert
  have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
    (le_refl _) hsurp
  rw [hs] at bound
  have heq := erdos1011_comap_card_eq_induce_card f hr
  omega

/- ## s=9, n=46 갈래 discharge -/

/-- 라벨링된 s=9 잔여: 간선+surplus ≤ 63 (n=46 허용량).
ℓ=5 간선 ≤15는 모델 가격 q=48, 16은 α≤5 이항 가격 47,
17은 α≤4 이항 가격 43. ℓ=7,9는 외곽 이분법+이항 가격+Mantel. -/
theorem erdos1011_assignment_nine_labelled_le_63_all {ℓ : Nat}
    (hℓ : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9)
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 9 ℓ ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 63 := by
  classical
  have price : ∀ k : Nat, k = 5 ∨ k = 7 ∨ k = 9 →
      (∀ J : Finset (Fin 9), K.IsIndepSet (J : Set (Fin 9)) →
        J.card ≤ 9 - (k + 1) / 2) →
      Erdos1011.supportSurplus A B ≤
        Erdos1011.Packing.Uniform.binomialBudget 9 k := by
    intro k hk cap
    have hkodd : Odd k := by rcases hk with rfl | rfl | rfl <;> decide
    exact Erdos1011.Extension.binomial_card_bound 9 k (by norm_num)
      (by norm_num) (by rcases hk with rfl | rfl | rfl <;> norm_num)
      (by rcases hk with rfl | rfl | rfl <;> norm_num) hkodd A B
      (fun I hi => ⟨(hA I hi).1, cap I (hA I hi).2⟩)
      (fun I hi => ⟨(hB I hi).1, cap I (hB I hi).2⟩) hcompat
  have mantel : K.edgeFinset.card ≤ 20 := by
    have h := htri.card_edgeFinset_le (r := 2)
    rw [Fintype.card_fin, turanNumber_two] at h
    norm_num at h
    exact h
  rcases hℓ with rfl | rfl | rfl
  · -- ℓ = 5
    have hedge : K.edgeFinset.card ≤ 17 := by
      have h := Erdos1011.edges_of_pentagon (s := 9) (by norm_num)
        (by norm_num) htri hcyc
      norm_num at h
      exact h
    by_cases hcard : K.edgeFinset.card ≤ 15
    · exact erdos1011_nine_labelled_le_63 hcyc hcard hA hB hcompat
    · by_cases h16 : K.edgeFinset.card = 16
      · rcases Erdos1011.Extension.cycle_exterior_dichotomy
            (by norm_num) (by norm_num) K htri hcyc with cap | small
        · have hsurp := price 7 (Or.inr (Or.inl rfl)) (by
            intro J hind
            have h := cap J hind
            norm_num at h ⊢
            omega)
          change Erdos1011.supportSurplus A B ≤ 47 at hsurp
          omega
        · norm_num at small
          omega
      · have h17 : K.edgeFinset.card = 17 := by omega
        rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
            (by norm_num) (by norm_num) K htri hcyc with cap | small
        · have hsurp := price 9 (Or.inr (Or.inr rfl)) (by
            intro J hind
            have h := cap J hind
            norm_num at h ⊢
            omega)
          change Erdos1011.supportSurplus A B ≤ 43 at hsurp
          omega
        · norm_num at small
          omega
  · -- ℓ = 7
    rcases Erdos1011.Extension.cycle_exterior_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | small
    · have hsurp := price 9 (Or.inr (Or.inr rfl)) (by
        intro J hind
        have h := cap J hind
        norm_num at h ⊢
        omega)
      change Erdos1011.supportSurplus A B ≤ 43 at hsurp
      omega
    · have hsurp := price 7 (Or.inr (Or.inl rfl)) (by
        intro J hind
        apply Erdos1011.Extension.cycle_independent (by norm_num)
          (by norm_num)
        intro x hx y hy hne hadj
        exact hind hx hy hne (hcyc hadj))
      change Erdos1011.supportSurplus A B ≤ 47 at hsurp
      norm_num at small
      omega
  · -- ℓ = 9
    have hsurp := price 9 (Or.inr (Or.inr rfl)) (by
      intro J hind
      apply Erdos1011.Extension.cycle_independent (by norm_num)
        (by norm_num)
      intro x hx y hy hne hadj
      exact hind hx hy hne (hcyc hadj))
    change Erdos1011.supportSurplus A B ≤ 43 at hsurp
    rcases Erdos1011.Extension.cycle_exterior_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | small
    · omega
    · norm_num at small
      omega

/-- s=9, n=46 갈래는 가정 없이 성립한다. -/
theorem erdos1011_assignment_nine_branch_46 :
    Erdos1011.Five.ResidualBranchBound 46 9 := by
  apply erdos1011_branchBound_of_labelled (q := 63) (by decide)
  intro H u v hH huv _hD _hA _hB hs
  classical
  obtain ⟨ℓ, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  have hℓ : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 := by
    obtain ⟨a, ha⟩ := hodd
    omega
  intro _inst
  refine ⟨f, hr, fun A B hAi hBi hDC => ?_⟩
  exact erdos1011_assignment_nine_labelled_le_63_all hℓ
    (hH.1.1.comap (Embedding.comap f H).isContained)
    (fun x y h => hcycle h) hAi hBi hDC

/-- n=46은 s=10 갈래만 남는다. -/
theorem erdos1011_assignment_exact_46_of_branch_10
    (h10 : Erdos1011.Five.ResidualBranchBound 46 10) :
    IsLeast (Erdos1011.thresholds 5 46) ((46 - 6) ^ 2 / 4 + 6) :=
  erdos1011_exact_46_of_branches_9_10 erdos1011_assignment_nine_branch_46 h10

/-- n=40..46 일반형: s=8,9 가정은 n<46인 경우에만 필요하다
(n=46에서는 둘 다 discharge됐다). -/
theorem erdos1011_exact_40_46_of_branch_10_and_below {n : Nat}
    (hn : 40 ≤ n) (hn' : n ≤ 46)
    (h8 : n < 46 → Erdos1011.Five.ResidualBranchBound n 8)
    (h9 : n < 46 → Erdos1011.Five.ResidualBranchBound n 9)
    (h10 : Erdos1011.Five.ResidualBranchBound n 10) :
    IsLeast (Erdos1011.thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) := by
  by_cases hn46 : n = 46
  · subst hn46
    exact erdos1011_assignment_exact_46_of_branch_10 h10
  · exact Erdos1011.Five.exact_40_46_of_branches_8_9_10 hn hn'
      (h8 (by omega)) (h9 (by omega)) h10

#print axioms erdos1011_supportSurplus_le_of_mask_rows_rainbow
#print axioms erdos1011_branchBound_of_mask_rainbow
#print axioms erdos1011_assignment_nine_branch_46
#print axioms erdos1011_assignment_exact_46_of_branch_10
#print axioms erdos1011_exact_40_46_of_branch_10_and_below
