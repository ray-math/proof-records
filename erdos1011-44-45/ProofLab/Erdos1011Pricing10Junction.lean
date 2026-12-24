import ProofLab.Erdos1011ModelJunction
import TenPentagon
import BinomialPacking
import PullSupports

/- Erdős #1011, s=10 갈래 접합 (2026-12-20).

담당은 별 모양이 아닌 경우였지만, coverage를 극단 그래프에서
직접 뽑으면 별 모양(e=19, α=6)까지 같은 가격으로 닫힌다.
그래서 이 파일은 n=46, s=10 갈래 전체를 discharge한다.

논법 (허용량 e(R)+surplus ≤ 81):
- ℓ=9: 외곽 이분법2로 α≤3 (새 이항 가격 surplus≤45, e≤24)
  또는 e≤22 (α≤5, vendored surplus≤59).
- ℓ=7: 이분법2로 α≤4 (새 이항 가격 surplus≤55, e≤24)
  또는 e≤21. 후자는 이분법1로 α≤5 (surplus≤59, 합≤80)
  또는 e≤19 (α≤6, coverage 가격 surplus≤62, 합≤81).
- ℓ=5: e≤21. 이분법2로 α≤5 (surplus≤59, 합≤80) 또는 e≤19.
  후자는 이분법1로 α≤6 (coverage surplus≤62, 합≤81)
  또는 e≤15 (α≤7, vendored surplus≤66, 합≤81).

α=6의 plain 이항 가격은 surplus≤63이라 1이 부족하다
(최악 행 값 126 = 2·63). 최악 행은 전부 비-full 행
(|R|=7,8)이고 full 행은 110 이하이므로, B 족이 잔여
정점 전체를 덮으면(coverage) PriceBridge의
coverage+slack 형태로 surplus≤62가 된다. coverage는
극단 그래프가 간선-극대 삼각형-없음(mtf)이라는 데서
나온다: 잔여 정점 x와 끝점 u의 비간선에는 공통 이웃이
있고, 그 이웃은 side B에 있어 x를 담은 B support를 준다.

α=3,4 가격도 vendored 표에 없어 새로 계산했다
(행별 최적 가격, 최악 행 값 90/110).
-/

open SimpleGraph

/- ## α=3,4,6 이항 가격표 -/

/-- 행별 최적 가격 (a,b)를 10비트씩 packed한 표.
인덱스는 |R|*7+|J|, 항목은 a+32b. -/
def erdos1011PriceTable10 : Nat → Nat
  | 3 => 734961019569884849604908399323392584231021642990556818531941927422643895563370798026420361857866902052515861102215429897838523381908618812831249269623788833069938483323492238446266990106042904667139505144116233157151293440
  | 4 => 1123111068768563846838327537572092996444007785685123357472828228228477996695085451571629301436246267249072503608852103711601544433676336197009837751864368582015654842670943408631098489957108545515494824621552683077591816470528
  | 6 => 1954685164692145401409722911648397079690062112317107111872155574831926402311153742662827146572514125462918605800700825719575519856245988406849214695167395614660526858892320370328192274297647245546915917277743699287284756219670036480
  | _ => 0

def erdos1011BinomialPrice10 (α r j : Nat) : Nat × Nat :=
  let e := erdos1011PriceTable10 α / 1024 ^ (r * 7 + j) % 1024
  (e % 32, e / 32)

set_option maxRecDepth 65536 in
theorem erdos1011_binomial_rows10_alpha3 :
    ∀ r j : Fin 11, j.val ≤ r.val → j.val ≤ 3 →
      Erdos1011.Packing.Uniform.binomialRow 10 3 r.val j.val
        (erdos1011BinomialPrice10 3 r.val j.val).1
        (erdos1011BinomialPrice10 3 r.val j.val).2 < 92 := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem erdos1011_binomial_rows10_alpha4 :
    ∀ r j : Fin 11, j.val ≤ r.val → j.val ≤ 4 →
      Erdos1011.Packing.Uniform.binomialRow 10 4 r.val j.val
        (erdos1011BinomialPrice10 4 r.val j.val).1
        (erdos1011BinomialPrice10 4 r.val j.val).2 < 112 := by
  decide +kernel

-- α=6: 비-full 행은 126 이하, full 행은 110 이하.
-- coverage 형태의 상한 (비-full 127, full 125) 안에 든다.
set_option maxRecDepth 65536 in
theorem erdos1011_binomial_rows10_alpha6 :
    ∀ r j : Fin 11, j.val ≤ r.val → j.val ≤ 6 →
      Erdos1011.Packing.Uniform.binomialRow 10 6 r.val j.val
        (erdos1011BinomialPrice10 6 r.val j.val).1
        (erdos1011BinomialPrice10 6 r.val j.val).2 ≤
        if r.val = 10 then 125 else 127 := by
  decide +kernel

/- ## cap에서 surplus bound로 -/

theorem erdos1011_surplus_le_45_of_cap3
    {A B : Finset (Finset (Fin 10))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (cap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 3) :
    Erdos1011.supportSurplus A B ≤ 45 := by
  apply Erdos1011.Packing.Uniform.supportSurplus_le_of_binomial_rows
    (U := A ∪ B) Finset.subset_union_left Finset.subset_union_right
    hcompat (fun I hI => cap I (Finset.mem_union.mp hI))
  intro r j hr hjr hj
  exact ⟨(erdos1011BinomialPrice10 3 r j).1,
    (erdos1011BinomialPrice10 3 r j).2,
    erdos1011_binomial_rows10_alpha3 ⟨r, by omega⟩ ⟨j, by omega⟩ hjr hj⟩

theorem erdos1011_surplus_le_55_of_cap4
    {A B : Finset (Finset (Fin 10))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (cap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 4) :
    Erdos1011.supportSurplus A B ≤ 55 := by
  apply Erdos1011.Packing.Uniform.supportSurplus_le_of_binomial_rows
    (U := A ∪ B) Finset.subset_union_left Finset.subset_union_right
    hcompat (fun I hI => cap I (Finset.mem_union.mp hI))
  intro r j hr hjr hj
  exact ⟨(erdos1011BinomialPrice10 4 r j).1,
    (erdos1011BinomialPrice10 4 r j).2,
    erdos1011_binomial_rows10_alpha4 ⟨r, by omega⟩ ⟨j, by omega⟩ hjr hj⟩

/-- α≤6이고 B가 전체를 덮으면 surplus≤62. plain 가격(63)보다
1 강한 coverage+slack 형태이다. -/
theorem erdos1011_surplus_le_62_of_cap6_coverage
    {A B : Finset (Finset (Fin 10))}
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    (cap : ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ 6) :
    Erdos1011.supportSurplus A B ≤ 62 := by
  have size : ∀ I ∈ A ∪ B, I.card ≤ 6 :=
    fun I hI => cap I (Finset.mem_union.mp hI)
  apply erdos1011_supportSurplus_le_of_values_coverage (U := A ∪ B)
    Finset.subset_union_left Finset.subset_union_right hcompat hcov
  intro R J hJ hJR
  refine ⟨(erdos1011BinomialPrice10 6 R.card J.card).1,
    (erdos1011BinomialPrice10 6 R.card J.card).2, ?_⟩
  have hval := Erdos1011.Packing.Uniform.value_le_binomialRow (A ∪ B) R J
    hJR (erdos1011BinomialPrice10 6 R.card J.card).1
    (erdos1011BinomialPrice10 6 R.card J.card).2 size
  have hrow := erdos1011_binomial_rows10_alpha6
    ⟨R.card, by have := Finset.card_le_univ R; simp at this; omega⟩
    ⟨J.card, by have := Finset.card_le_univ J; simp at this; omega⟩
    (Finset.card_le_card hJR) (size J hJ)
  by_cases hR : R = Finset.univ
  · have hcard : R.card = 10 := by rw [hR]; simp
    rw [ite_eq_left hR, hcard]
    rw [hcard] at hval
    simp only [hcard, ite_true] at hrow
    omega
  · have hcard : R.card < 10 := by
      have hle : R.card ≤ 10 := by
        have := Finset.card_le_univ R; simp at this; omega
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd (Finset.eq_univ_of_card R (by simp [h])) hR
    rw [ite_eq_right hR]
    simp only [show ¬R.card = 10 by omega, ite_false] at hrow
    omega

/- ## 라벨링된 s=10 잔여 bound -/

/-- coverage가 있으면 ℓ=5,7,9 전부 e+surplus≤81.
별 모양(α=6, e=19)도 coverage 가격으로 포함된다. -/
theorem erdos1011_ten_labelled_le_81_of_coverage {ℓ : Nat}
    (hℓ : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9)
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 10 ℓ ≤ K)
    (he24 : K.edgeFinset.card ≤ 24)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 81 := by
  classical
  -- vendored 이항 가격: α≤5이면 59, α≤7이면 66.
  have price59 : (∀ I : Finset (Fin 10),
        K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5) →
      Erdos1011.supportSurplus A B ≤ 59 := by
    intro cap
    exact Erdos1011.Extension.binomial_card_bound 10 9 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) A B
      (fun I hi => ⟨(hA I hi).1, cap I (hA I hi).2⟩)
      (fun I hi => ⟨(hB I hi).1, cap I (hB I hi).2⟩) hcompat
  have price66 : (∀ I : Finset (Fin 10),
        K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 7) →
      Erdos1011.supportSurplus A B ≤ 66 := by
    intro cap
    exact Erdos1011.Extension.binomial_card_bound 10 5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) A B
      (fun I hi => ⟨(hA I hi).1, cap I (hA I hi).2⟩)
      (fun I hi => ⟨(hB I hi).1, cap I (hB I hi).2⟩) hcompat
  have capAB : ∀ {α : Nat},
      (∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) →
        I.card ≤ α) →
      ∀ I : Finset (Fin 10), I ∈ A ∨ I ∈ B → I.card ≤ α := by
    intro α cap I hI
    rcases hI with hI | hI
    · exact cap I (hA I hI).2
    · exact cap I (hB I hI).2
  -- 사이클만으로 얻는 일반 cap: α ≤ 10 - (ℓ+1)/2.
  have capGen : ∀ I : Finset (Fin 10),
      K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 10 - (ℓ + 1) / 2 := by
    intro I hI
    apply Erdos1011.Extension.cycle_independent (by omega) (by omega)
    intro x hx y hy hne hadj
    exact hI hx hy hne (hcyc hadj)
  rcases hℓ with rfl | rfl | rfl
  · -- ℓ=5: e≤21.
    have he21 : K.edgeFinset.card ≤ 21 := by
      have h := Erdos1011.edges_of_pentagon (s := 10) (by norm_num)
        (by norm_num) htri hcyc
      norm_num at h
      omega
    rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | he
    · have q := price59 (fun I hI => by have := cap I hI; omega)
      omega
    · have he19 : K.edgeFinset.card ≤ 19 := by
        change K.edgeFinset.card ≤ _ at he
        norm_num at he
        omega
      rcases Erdos1011.Extension.cycle_exterior_dichotomy
          (by norm_num) (by norm_num) K htri hcyc with cap | he15
      · have q := erdos1011_surplus_le_62_of_cap6_coverage hcompat hcov
          (capAB (fun I hI => by have := cap I hI; omega))
        omega
      · have he15' : K.edgeFinset.card ≤ 15 := by
          norm_num at he15
          omega
        have q := price66 (fun I hI => by have := capGen I hI; omega)
        omega
  · -- ℓ=7.
    rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | he
    · have q := erdos1011_surplus_le_55_of_cap4 hcompat
        (capAB (fun I hI => by have := cap I hI; omega))
      omega
    · have he21 : K.edgeFinset.card ≤ 21 := by
        norm_num at he
        omega
      rcases Erdos1011.Extension.cycle_exterior_dichotomy
          (by norm_num) (by norm_num) K htri hcyc with cap | he19
      · have q := price59 (fun I hI => by have := cap I hI; omega)
        omega
      · have he19' : K.edgeFinset.card ≤ 19 := by
          norm_num at he19
          omega
        have q := erdos1011_surplus_le_62_of_cap6_coverage hcompat hcov
          (capAB (fun I hI => by have := capGen I hI; omega))
        omega
  · -- ℓ=9.
    rcases Erdos1011.Extension.cycle_exterior_two_dichotomy
        (by norm_num) (by norm_num) K htri hcyc with cap | he
    · have q := erdos1011_surplus_le_45_of_cap3 hcompat
        (capAB (fun I hI => by have := cap I hI; omega))
      omega
    · have he22 : K.edgeFinset.card ≤ 22 := by
        norm_num at he
        omega
      have q := price59 (fun I hI => by have := capGen I hI; omega)
      omega

/- ## coverage 도출과 갈래 discharge -/

/-- 극단 그래프에서는 pulled B 족이 잔여 정점 전체를 덮는다.
잔여 정점 x와 끝점 u의 비간선에 공통 이웃 w가 있고,
w는 side B에 있어 x를 담은 support를 준다. -/
theorem erdos1011_pulledB_coverage {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : Erdos1011.HighExtremal 5 n H) (_huv : H.Adj u v)
    (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v) :
    ∀ t : Fin s, ∃ J ∈ Erdos1011.kernelPullSupportFamilyEmbedding f
      (Erdos1011.supportFamilyB H u v), t ∈ J := by
  intro t
  have hx : f t ∈ Erdos1011.residualSet H u v := by
    have h : f t ∈ Set.range f := ⟨t, rfl⟩
    rwa [hr] at h
  have hx' := hx
  obtain ⟨hxu, hxv, hnu, hnv⟩ := hx
  have hmax := Erdos1011.edge_maximal_of_edgeCount_max hH.1 hH.2
  obtain ⟨w, hxw, huw⟩ := Erdos1011.common_neighbor_of_edge_maximal hmax
    hxu (fun h => hnu h.symm)
  have hwv : w ≠ v := fun h => hnv (h ▸ hxw).symm
  have hxI : f t ∈ Erdos1011.residualTypeFinset H u v w :=
    Erdos1011.mem_residualTypeFinset_iff.mpr ⟨hxw.symm, hx'⟩
  have hI : Erdos1011.residualTypeFinset H u v w ∈
      Erdos1011.supportFamilyB H u v := by
    apply Erdos1011.mem_supportFamilyB_iff.mpr
    refine ⟨w, Erdos1011.mem_nonemptyBTypeVertices_iff.mpr
      ⟨Erdos1011.mem_edgeSideBSet_iff.mpr ⟨huw, hwv⟩,
        ⟨f t, hxw.symm, hx'⟩⟩, rfl⟩
  exact ⟨(Erdos1011.residualTypeFinset H u v w).preimage f
      f.injective.injOn,
    Finset.mem_image.mpr ⟨_, hI, rfl⟩,
    Finset.mem_preimage.mpr hxI⟩

/-- s=10, n=46 갈래는 가정 없이 성립한다. -/
theorem erdos1011_ten_branch_46 :
    Erdos1011.Five.ResidualBranchBound 46 10 := by
  intro H u v hH huv hD hA hB hs
  classical
  have compat := Erdos1011.degreeCompatible_of_degree_sum_max
    hH huv hD hA hB
  obtain ⟨ℓ, hlo, hhi, hodd, f, hr, hcycle⟩ :=
    Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  have hℓ : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 := by
    obtain ⟨a, ha⟩ := hodd
    omega
  have hcyc : Erdos1011.cycleGraph 10 ℓ ≤ H.comap f :=
    fun x y h => hcycle h
  have htri : (H.comap f).CliqueFree 3 :=
    hH.1.1.comap (Embedding.comap f H).isContained
  have heq := erdos1011_comap_card_eq_induce_card f hr
  have he24 : (H.comap f).edgeFinset.card ≤ 24 := by
    have hlt := Erdos1011.strict_residual_edge_bound hH.1 huv hs
    have hbudget : Erdos1011.kernelMantelBudget 10 = 25 := by
      unfold Erdos1011.kernelMantelBudget
      norm_num
    omega
  obtain ⟨hAi, hBi, hcompat, hsurEq⟩ :=
    Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hcov := erdos1011_pulledB_coverage hH huv f hr
  have hsum := erdos1011_ten_labelled_le_81_of_coverage hℓ htri hcyc he24
    hAi hBi hcompat hcov
  have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
    (e := (H.induce (Erdos1011.residualFinset H u v :
      Set (Fin 46))).edgeFinset.card)
    (q := 81 - (H.induce (Erdos1011.residualFinset H u v :
      Set (Fin 46))).edgeFinset.card)
    le_rfl (by omega)
  rw [hs] at bound
  norm_num at bound ⊢
  omega

/-- n=46은 s=9 갈래만 남는다 (s=8은 ModelJunction, s=10은 여기). -/
theorem erdos1011_exact_46_of_branch_9
    (h9 : Erdos1011.Five.ResidualBranchBound 46 9) :
    IsLeast (Erdos1011.thresholds 5 46) ((46 - 6) ^ 2 / 4 + 6) :=
  erdos1011_exact_46_of_branches_9_10 h9 erdos1011_ten_branch_46

#print axioms erdos1011_ten_branch_46
#print axioms erdos1011_exact_46_of_branch_9
