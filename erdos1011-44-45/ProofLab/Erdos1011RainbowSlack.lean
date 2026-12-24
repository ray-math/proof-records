import ProofLab.Erdos1011PriceBridge

/- Erdős #1011 rainbow slack / exact cover 다리 (2026-12-20).

빠진 연결 4번: critical 채색과 min|F| 계산에서 slack 하한을 뽑는
다리다. pricing41.py의 RainbowData.min_F / pricing42.py의
slack_bound가 쓰는 논법을 Finset 언어로 형식화한다.

설정: 잔여 정점 Fin s, 독립집합 universe U, B ⊆ U인 지지집합족,
P에 대한 타이트 합집합이 S 안에 들어간다 (보통 S = 타이트 합집합).
채색 c가 S에 대해 critical이라는 것은 S 안에 들어간 U의 원소 중
rainbow인 것이 없다는 뜻이다. non-tight B 원소 족 F에서 S 안에
들어간 원소를 빼면 F'은

  * F' ⊆ U이고 원소가 어느 것도 S 안에 들어가지 않으며,
  * coverage 때문에 univ \ S를 덮고,
  * rainbow 조건 때문에 critical 채색 전부를 rainbow로 덮는다

(coverage/rainbow 증인 J는 타이트일 수 없다: 타이트하면 J ⊆ S인데
coverage 증인은 S 밖 정점을 담고, rainbow 증인은 critical 정의에
어긋난다). 각 non-tight 원소는 slack에 1 이상 기여하므로
slack(P,B) ≥ |F| ≥ |F'|이고, 따라서 exact cover 최소값
min|F| (erdos1011MinRainbowCover) 이하로 slack이 내려갈 수 없다.
이것이 가격 다리(Erdos1011PriceBridge)의 slack 가정을 채우는
형태이며, 파일 끝의
erdos1011_supportSurplus_le_of_values_rainbow가 그 결합이다.

min|F| 하한을 실제로 계산하는 경로는 두 가지다.
  1. exact: branch-and-bound 검사기 erdos1011CanCover (요구사항
     하나를 골라 그것을 덮는 후보마다 분기, 깊이 k). 건전성은
     erdos1011_canCover_of_forall_req로 증명했고, 검사가 false면
     slack ≥ k+1이다. 파이썬 min_F와 달리 지배 후보 제거와
     희소 요구사항 선택이 없어 실제 모델에서 커널 비용은 미측정이다.
     powerset 전수 형태도 있다
     (erdos1011_le_slack_of_no_cover_below_powerset).
  2. 가중치 인증서: 요구사항(univ \ S의 정점 + critical 채색)에
     가중치를 주고 후보 J마다 덮는 가중치 합 ≤ D, 전체 가중치
     ≥ k·D이면 |F| ≥ k이다 (set cover LP 쌍대). 후보 검사가
     |U|에 선형이라 decide로 검사할 수 있지만, exact min보다
     약할 수 있다 (integrality gap).

아직 없는 것: 모델 마스크/간선 목록에서 U와 proper 3-채색 목록을
만드는 접합 (erdos1011IndepMasks, erdos1011Colourings와의 연결),
지배 후보 제거 등 검사기 최적화, 모델별 min|F| 수치 검사.
목록은 notes/erdos1011.md 참조.
-/

/-- 채색 c에서 J가 rainbow: 세 색이 모두 J 안에 나타난다.
vendored rich_pull_A/B의 결론 형태와 같다. -/
def Erdos1011Rainbow {s : Nat} (c : Fin s → Fin 3)
    (J : Finset (Fin s)) : Prop :=
  ∀ d : Fin 3, ∃ v ∈ J, c v = d

instance {s : Nat} (c : Fin s → Fin 3) (J : Finset (Fin s)) :
    Decidable (Erdos1011Rainbow c J) := by
  unfold Erdos1011Rainbow
  infer_instance

/-- c가 S에 대해 critical: S 안에 들어간 universe 원소 중
rainbow인 것이 없다 (pricing41.py의 critical_mask). -/
def Erdos1011Critical {s : Nat} (U : Finset (Finset (Fin s)))
    (S : Finset (Fin s)) (c : Fin s → Fin 3) : Prop :=
  ∀ I ∈ U, I ⊆ S → ¬ Erdos1011Rainbow c I

instance {s : Nat} (U : Finset (Finset (Fin s))) (S : Finset (Fin s))
    (c : Fin s → Fin 3) : Decidable (Erdos1011Critical U S c) := by
  unfold Erdos1011Critical
  infer_instance

/-- 채색 목록 중 S에 대해 critical인 것들. -/
def erdos1011CriticalColourings {s : Nat}
    (U : Finset (Finset (Fin s))) (S : Finset (Fin s))
    (cols : Finset (Fin s → Fin 3)) : Finset (Fin s → Fin 3) :=
  cols.filter (Erdos1011Critical U S)

theorem erdos1011_mem_criticalColourings {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {cols : Finset (Fin s → Fin 3)} {c : Fin s → Fin 3} :
    c ∈ erdos1011CriticalColourings U S cols ↔
      c ∈ cols ∧ Erdos1011Critical U S c :=
  Finset.mem_filter

/-- exact cover 족: universe의 부분족으로, 원소가 S 안에 들어가지
않고, univ \ S를 덮고, critical 채색 전부를 rainbow로 덮는다.
pricing41.py의 min_F가 최소 크기를 재는 족이다. -/
def Erdos1011RainbowCover {s : Nat} (U : Finset (Finset (Fin s)))
    (S : Finset (Fin s)) (crit : Finset (Fin s → Fin 3))
    (F : Finset (Finset (Fin s))) : Prop :=
  F ⊆ U ∧ (∀ J ∈ F, ¬ J ⊆ S) ∧
    (∀ v : Fin s, v ∉ S → ∃ J ∈ F, v ∈ J) ∧
    (∀ c ∈ crit, ∃ J ∈ F, Erdos1011Rainbow c J)

instance {s : Nat} (U : Finset (Finset (Fin s))) (S : Finset (Fin s))
    (crit : Finset (Fin s → Fin 3)) (F : Finset (Finset (Fin s))) :
    Decidable (Erdos1011RainbowCover U S crit F) := by
  unfold Erdos1011RainbowCover
  infer_instance

/-- exact cover 최소값 min|F|. cover가 없으면 sInf ∅ = 0이지만,
아래 정리들은 cover 존재 하에서만 이 값을 쓴다. -/
noncomputable def erdos1011MinRainbowCover {s : Nat} (U : Finset (Finset (Fin s)))
    (S : Finset (Fin s)) (crit : Finset (Fin s → Fin 3)) : Nat :=
  sInf {k | ∃ F, Erdos1011RainbowCover U S crit F ∧ F.card = k}

theorem erdos1011_minRainbowCover_le_of_cover {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {F : Finset (Finset (Fin s))}
    (hF : Erdos1011RainbowCover U S crit F) :
    erdos1011MinRainbowCover U S crit ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

theorem erdos1011_exists_cover_card_eq_minRainbowCover {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {F : Finset (Finset (Fin s))}
    (hF : Erdos1011RainbowCover U S crit F) :
    ∃ G, Erdos1011RainbowCover U S crit G ∧
      G.card = erdos1011MinRainbowCover U S crit :=
  Nat.sInf_mem (s := {k | ∃ G, Erdos1011RainbowCover U S crit G ∧
    G.card = k}) ⟨F.card, ⟨F, hF, rfl⟩⟩

/-- 모든 cover의 크기가 k 이상이면 min|F| ≥ k (cover 존재 필요). -/
theorem erdos1011_le_minRainbowCover_of_forall_cover {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {F : Finset (Finset (Fin s))}
    (hF : Erdos1011RainbowCover U S crit F) {k : Nat}
    (h : ∀ G, Erdos1011RainbowCover U S crit G → k ≤ G.card) :
    k ≤ erdos1011MinRainbowCover U S crit := by
  obtain ⟨G, hG, hcard⟩ :=
    erdos1011_exists_cover_card_eq_minRainbowCover hF
  rw [← hcard]
  exact h G hG

/- non-tight 족과 slack. -/

theorem erdos1011_tight_subset_tightUnion {s : Nat}
    {P B : Finset (Finset (Fin s))} {J : Finset (Fin s)}
    (hJ : J ∈ Erdos1011.supportTightMembers P B) :
    J ⊆ Erdos1011.supportTightUnion P B := by
  intro v hv
  exact Erdos1011.mem_supportTightUnion_iff.mpr
    ⟨J, (Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2, hv⟩

/-- non-tight B 원소는 각각 slack에 1 이상 기여한다:
slack(P,B) ≥ |B \ tight|. -/
theorem erdos1011_card_nontight_le_slack {s : Nat}
    {P B : Finset (Finset (Fin s))}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J) :
    (B \ Erdos1011.supportTightMembers P B).card ≤
      Erdos1011.Packing.slack P B := by
  have h1 : (B \ Erdos1011.supportTightMembers P B).card =
      ∑ _J ∈ B \ Erdos1011.supportTightMembers P B, 1 := by simp
  rw [h1]
  unfold Erdos1011.Packing.slack
  calc (∑ _J ∈ B \ Erdos1011.supportTightMembers P B, 1)
      ≤ ∑ J ∈ B \ Erdos1011.supportTightMembers P B,
          (Erdos1011.supportHits P J - J.card) := by
        apply Finset.sum_le_sum
        intro J hJ
        obtain ⟨hJB, hJtight⟩ := Finset.mem_sdiff.mp hJ
        have hne : Erdos1011.supportHits P J ≠ J.card := fun he =>
          hJtight (Finset.mem_filter.mpr ⟨hJB, he⟩)
        have hle := hdom J hJB
        omega
    _ ≤ ∑ J ∈ B, (Erdos1011.supportHits P J - J.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun _ _ _ => Nat.zero_le _)

/-- 핵심 구성: non-tight 족에서 S 안에 들어간 원소를 빼면
exact cover 족이 되고, 그 크기는 slack 이하이다.
rainbow 조건은 critical 채색에 대해서만 필요하다. -/
theorem erdos1011_exists_rainbowCover_card_le_slack {s : Nat}
    {P B U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J)
    (hB : B ⊆ U)
    (hS : Erdos1011.supportTightUnion P B ⊆ S)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcrit : ∀ c ∈ crit, Erdos1011Critical U S c)
    (hrainbow : ∀ c ∈ crit, ∃ J ∈ B, Erdos1011Rainbow c J) :
    ∃ F, Erdos1011RainbowCover U S crit F ∧
      F.card ≤ Erdos1011.Packing.slack P B := by
  classical
  set F := (B \ Erdos1011.supportTightMembers P B).filter
    (fun J => ¬ J ⊆ S) with hFdef
  have hmem : ∀ {J : Finset (Fin s)}, J ∈ F ↔
      J ∈ B ∧ J ∉ Erdos1011.supportTightMembers P B ∧ ¬ J ⊆ S := by
    intro J
    simp [hFdef, and_assoc]
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro J hJ
    exact hB (hmem.mp hJ).1
  · intro J hJ
    exact (hmem.mp hJ).2.2
  · intro v hv
    obtain ⟨J, hJB, hvJ⟩ := hcov v
    have hnotsub : ¬ J ⊆ S := fun hsub => hv (hsub hvJ)
    have hnottight : J ∉ Erdos1011.supportTightMembers P B := fun ht =>
      hv (hS (erdos1011_tight_subset_tightUnion ht hvJ))
    exact ⟨J, hmem.mpr ⟨hJB, hnottight, hnotsub⟩, hvJ⟩
  · intro c hc
    obtain ⟨J, hJB, hr⟩ := hrainbow c hc
    have hnotsub : ¬ J ⊆ S := fun hsub =>
      hcrit c hc J (hB hJB) hsub hr
    have hnottight : J ∉ Erdos1011.supportTightMembers P B := fun ht =>
      hnotsub ((erdos1011_tight_subset_tightUnion ht).trans hS)
    exact ⟨J, hmem.mpr ⟨hJB, hnottight, hnotsub⟩, hr⟩
  · exact le_trans (Finset.card_filter_le _ _)
      (erdos1011_card_nontight_le_slack hdom)

/-- slack 하한 (일반형): 모든 exact cover 족의 크기가 k 이상이면
slack(P,B) ≥ k. -/
theorem erdos1011_le_slack_of_forall_rainbowCover {s : Nat}
    {P B U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {k : Nat}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J)
    (hB : B ⊆ U)
    (hS : Erdos1011.supportTightUnion P B ⊆ S)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcrit : ∀ c ∈ crit, Erdos1011Critical U S c)
    (hrainbow : ∀ c ∈ crit, ∃ J ∈ B, Erdos1011Rainbow c J)
    (hcover : ∀ F, Erdos1011RainbowCover U S crit F → k ≤ F.card) :
    k ≤ Erdos1011.Packing.slack P B := by
  obtain ⟨F, hF, hcard⟩ := erdos1011_exists_rainbowCover_card_le_slack
    hdom hB hS hcov hcrit hrainbow
  exact le_trans (hcover F hF) hcard

/-- slack 하한 (exact min 형태): slack(P,B) ≥ min|F|.
가격 다리의 t(타이트 합집합)으로 쓸 값이다. -/
theorem erdos1011_minRainbowCover_le_slack {s : Nat}
    {P B U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J)
    (hB : B ⊆ U)
    (hS : Erdos1011.supportTightUnion P B ⊆ S)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcrit : ∀ c ∈ crit, Erdos1011Critical U S c)
    (hrainbow : ∀ c ∈ crit, ∃ J ∈ B, Erdos1011Rainbow c J) :
    erdos1011MinRainbowCover U S crit ≤
      Erdos1011.Packing.slack P B := by
  obtain ⟨F, hF, hcard⟩ := erdos1011_exists_rainbowCover_card_le_slack
    hdom hB hS hcov hcrit hrainbow
  exact le_trans (erdos1011_minRainbowCover_le_of_cover hF) hcard

/-- exact 전수 검사 형태: U의 부분족 중 크기 k 미만인 cover가
없으면 slack ≥ k. 가설은 decidable이라 작은 universe에서는
decide로 검사할 수 있다. -/
theorem erdos1011_le_slack_of_no_cover_below_powerset {s : Nat}
    {P B U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {k : Nat}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J)
    (hB : B ⊆ U)
    (hS : Erdos1011.supportTightUnion P B ⊆ S)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcrit : ∀ c ∈ crit, Erdos1011Critical U S c)
    (hrainbow : ∀ c ∈ crit, ∃ J ∈ B, Erdos1011Rainbow c J)
    (hcheck : ∀ F ∈ U.powerset,
      Erdos1011RainbowCover U S crit F → k ≤ F.card) :
    k ≤ Erdos1011.Packing.slack P B :=
  erdos1011_le_slack_of_forall_rainbowCover hdom hB hS hcov hcrit
    hrainbow (fun F hF =>
      hcheck F (Finset.mem_powerset.mpr hF.1) hF)

/-- rainbow 배제: S = univ에 대해 critical인 채색이 있으면
(rainbow 독립집합이 없는 proper 3-채색) rainbow 조건과 모순이라
그런 잔여 그래프는 나타날 수 없다 (pricing43의 e=13 배제). -/
theorem erdos1011_false_of_critical_univ {s : Nat}
    {B U : Finset (Finset (Fin s))} {cols : Finset (Fin s → Fin 3)}
    (hB : B ⊆ U)
    (hrainbow : ∀ c ∈ cols, ∃ J ∈ B, Erdos1011Rainbow c J)
    {c : Fin s → Fin 3} (hc : c ∈ cols)
    (hcrit : Erdos1011Critical U Finset.univ c) : False := by
  obtain ⟨J, hJB, hr⟩ := hrainbow c hc
  exact hcrit J (hB hJB) (Finset.subset_univ J) hr

/- 가중치 인증서 (set cover LP 쌍대): 요구사항 가중치로
min|F| 하한을 후보 선형 검사로 인증한다. -/

/-- 후보 J가 덮는 요구사항 가중치 합. -/
def erdos1011RainbowReqWeight {s : Nat} (S : Finset (Fin s))
    (crit : Finset (Fin s → Fin 3)) (wv : Fin s → Nat)
    (wc : (Fin s → Fin 3) → Nat) (J : Finset (Fin s)) : Nat :=
  (∑ v ∈ Finset.univ \ S, if v ∈ J then wv v else 0) +
    (∑ c ∈ crit, if Erdos1011Rainbow c J then wc c else 0)

/-- 요구사항 전체 가중치. -/
def erdos1011RainbowReqTotal {s : Nat} (S : Finset (Fin s))
    (crit : Finset (Fin s → Fin 3)) (wv : Fin s → Nat)
    (wc : (Fin s → Fin 3) → Nat) : Nat :=
  (∑ v ∈ Finset.univ \ S, wv v) + (∑ c ∈ crit, wc c)

theorem erdos1011_rainbowReqTotal_le_sum_cover {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {F : Finset (Finset (Fin s))}
    (hF : Erdos1011RainbowCover U S crit F)
    (wv : Fin s → Nat) (wc : (Fin s → Fin 3) → Nat) :
    erdos1011RainbowReqTotal S crit wv wc ≤
      ∑ J ∈ F, erdos1011RainbowReqWeight S crit wv wc J := by
  classical
  have hv : (∑ v ∈ Finset.univ \ S, wv v) ≤
      ∑ J ∈ F, ∑ v ∈ Finset.univ \ S, if v ∈ J then wv v else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v hv
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    obtain ⟨J, hJF, hvJ⟩ := hF.2.2.1 v hvS
    calc wv v = (if v ∈ J then wv v else 0) := by simp [hvJ]
      _ ≤ ∑ K ∈ F, if v ∈ K then wv v else 0 :=
        Finset.single_le_sum
          (f := fun K => if v ∈ K then wv v else 0)
          (fun K _ => Nat.zero_le _) hJF
  have hc : (∑ c ∈ crit, wc c) ≤
      ∑ J ∈ F, ∑ c ∈ crit,
        if Erdos1011Rainbow c J then wc c else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro c hc
    obtain ⟨J, hJF, hr⟩ := hF.2.2.2 c hc
    calc wc c = (if Erdos1011Rainbow c J then wc c else 0) := by
          simp [hr]
      _ ≤ ∑ K ∈ F, if Erdos1011Rainbow c K then wc c else 0 :=
        Finset.single_le_sum
          (f := fun K => if Erdos1011Rainbow c K then wc c else 0)
          (fun K _ => Nat.zero_le _) hJF
  unfold erdos1011RainbowReqTotal erdos1011RainbowReqWeight
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add hv hc

/-- 가중치 인증서 → cover 크기 하한: 후보마다 덮는 가중치 ≤ D,
전체 가중치 ≥ k·D이면 |F| ≥ k. -/
theorem erdos1011_le_card_of_rainbow_weight_certificate {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {F : Finset (Finset (Fin s))}
    (hF : Erdos1011RainbowCover U S crit F)
    (wv : Fin s → Nat) (wc : (Fin s → Fin 3) → Nat) {D k : Nat}
    (hD : 0 < D)
    (hcand : ∀ J ∈ F, erdos1011RainbowReqWeight S crit wv wc J ≤ D)
    (htotal : k * D ≤ erdos1011RainbowReqTotal S crit wv wc) :
    k ≤ F.card := by
  have hsum : (∑ J ∈ F, erdos1011RainbowReqWeight S crit wv wc J) ≤
      F.card * D := by
    calc (∑ J ∈ F, erdos1011RainbowReqWeight S crit wv wc J)
        ≤ ∑ _J ∈ F, D := Finset.sum_le_sum hcand
      _ = F.card * D := by simp [Finset.sum_const]
  have hmul : k * D ≤ F.card * D :=
    le_trans htotal
      (le_trans (erdos1011_rainbowReqTotal_le_sum_cover hF wv wc) hsum)
  exact Nat.le_of_mul_le_mul_right hmul hD

/-- 가중치 인증서 → slack 하한. 후보 검사는 U 전체에 대해
∀ J ∈ U, ¬J ⊆ S → 가중치 ≤ D 형태라 decide로 검사할 수 있다. -/
theorem erdos1011_le_slack_of_rainbow_weight_certificate {s : Nat}
    {P B U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {k D : Nat}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J)
    (hB : B ⊆ U)
    (hS : Erdos1011.supportTightUnion P B ⊆ S)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcrit : ∀ c ∈ crit, Erdos1011Critical U S c)
    (hrainbow : ∀ c ∈ crit, ∃ J ∈ B, Erdos1011Rainbow c J)
    (wv : Fin s → Nat) (wc : (Fin s → Fin 3) → Nat)
    (hD : 0 < D)
    (hcand : ∀ J ∈ U, ¬ J ⊆ S →
      erdos1011RainbowReqWeight S crit wv wc J ≤ D)
    (htotal : k * D ≤ erdos1011RainbowReqTotal S crit wv wc) :
    k ≤ Erdos1011.Packing.slack P B :=
  erdos1011_le_slack_of_forall_rainbowCover hdom hB hS hcov hcrit
    hrainbow (fun _F hF =>
      erdos1011_le_card_of_rainbow_weight_certificate hF wv wc hD
        (fun J hJF => hcand J (hF.1 hJF) (hF.2.1 J hJF)) htotal)


/- exact cover branch-and-bound 검사기: 요구사항(밖 정점 또는
critical 채색) 목록을 후보 k개 이하로 덮을 수 있는지를 검사한다.
파이썬 min_F의 can()과 같은 분기 구조이되, 요구사항 선택은
목록 첫 원소로 고정하고 지배 후보 제거는 하지 않는다. -/

/-- cover 요구사항: S 밖 정점 또는 critical 채색. -/
abbrev Erdos1011RainbowReq (s : Nat) :=
  Fin s ⊕ (Fin s → Fin 3)

/-- 후보 J가 요구사항을 덮는가. -/
def Erdos1011ReqCovered {s : Nat} (J : Finset (Fin s)) :
    Erdos1011RainbowReq s → Prop
  | Sum.inl v => v ∈ J
  | Sum.inr c => Erdos1011Rainbow c J

instance {s : Nat} (J : Finset (Fin s)) (q : Erdos1011RainbowReq s) :
    Decidable (Erdos1011ReqCovered J q) := by
  cases q <;> unfold Erdos1011ReqCovered <;> infer_instance

/-- S와 crit에 대한 요구사항 전체 목록. -/
noncomputable def erdos1011RainbowReqs {s : Nat} (S : Finset (Fin s))
    (crit : Finset (Fin s → Fin 3)) : List (Erdos1011RainbowReq s) :=
  (Finset.univ \ S).toList.map Sum.inl ++ crit.toList.map Sum.inr

/-- 후보 목록 cands의 원소 k개 이하로 요구사항을 전부 덮을 수
있는가. 첫 요구사항을 덮는 후보마다 분기한다. -/
def erdos1011CanCover {s : Nat} (cands : List (Finset (Fin s))) :
    Nat → List (Erdos1011RainbowReq s) → Bool
  | 0, reqs => reqs.isEmpty
  | _ + 1, [] => true
  | k + 1, r :: reqs =>
      (cands.filter (fun J => Erdos1011ReqCovered J r)).any
        (fun J => erdos1011CanCover cands k
          ((r :: reqs).filter (fun q => ¬ Erdos1011ReqCovered J q)))

/-- 검사기 건전성: 족 F가 요구사항을 전부 덮고 |F| ≤ k이며
F의 원소가 후보 목록에 있으면 검사는 true이다. -/
theorem erdos1011_canCover_of_forall_req {s : Nat}
    {cands : List (Finset (Fin s))} :
    ∀ (k : Nat) (F : Finset (Finset (Fin s)))
      (reqs : List (Erdos1011RainbowReq s)),
      (∀ J ∈ F, J ∈ cands) → F.card ≤ k →
      (∀ q ∈ reqs, ∃ J ∈ F, Erdos1011ReqCovered J q) →
      erdos1011CanCover cands k reqs = true := by
  intro k
  induction k with
  | zero =>
      intro F reqs _ hcard hreqs
      cases reqs with
      | nil => rfl
      | cons r reqs =>
          obtain ⟨J, hJF, -⟩ := hreqs r List.mem_cons_self
          have hpos : 0 < F.card := Finset.card_pos.mpr ⟨J, hJF⟩
          omega
  | succ k ih =>
      intro F reqs hcands hcard hreqs
      cases reqs with
      | nil => rfl
      | cons r reqs =>
          obtain ⟨J, hJF, hJr⟩ := hreqs r List.mem_cons_self
          unfold erdos1011CanCover
          rw [List.any_eq_true]
          refine ⟨J, List.mem_filter.mpr ⟨hcands J hJF, by simp [hJr]⟩, ?_⟩
          apply ih (F.erase J)
          · intro K hK
            exact hcands K (Finset.mem_of_mem_erase hK)
          · have hcard' : (F.erase J).card = F.card - 1 :=
              Finset.card_erase_of_mem hJF
            have hpos : 0 < F.card := Finset.card_pos.mpr ⟨J, hJF⟩
            omega
          · intro q hq
            obtain ⟨hqreqs, hqnot⟩ := List.mem_filter.mp hq
            have hqnot' : ¬ Erdos1011ReqCovered J q := by
              simpa using hqnot
            obtain ⟨K, hKF, hKq⟩ := hreqs q hqreqs
            have hKJ : K ≠ J := fun he => hqnot' (he ▸ hKq)
            exact ⟨K, Finset.mem_erase.mpr ⟨hKJ, hKF⟩, hKq⟩

/-- cover 족은 요구사항 목록 전체를 덮는다. -/
theorem erdos1011_forall_req_of_rainbowCover {s : Nat}
    {U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {F : Finset (Finset (Fin s))}
    (hF : Erdos1011RainbowCover U S crit F) :
    ∀ q ∈ erdos1011RainbowReqs S crit,
      ∃ J ∈ F, Erdos1011ReqCovered J q := by
  intro q hq
  unfold erdos1011RainbowReqs at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have hvS : v ∉ S :=
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hv)).2
    obtain ⟨J, hJF, hvJ⟩ := hF.2.2.1 v hvS
    exact ⟨J, hJF, hvJ⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    obtain ⟨J, hJF, hr⟩ := hF.2.2.2 c (Finset.mem_toList.mp hc)
    exact ⟨J, hJF, hr⟩

/-- exact 검사 → slack 하한: 후보 목록 cands(U를 포함)의 원소
k개로 요구사항 목록 reqs(전부 진짜 요구사항)를 덮을 수 없으면
slack ≥ k+1. cands와 reqs를 리터럴 목록으로 주면 검사는 Bool이라
decide로 평가할 수 있다 (Finset.toList는 noncomputable이라
커널이 축소 못 하므로 목록을 명시적으로 받는다). 요구사항을
일부 빼면 bound가 약해질 뿐 건전성은 유지된다. -/
theorem erdos1011_succ_le_slack_of_canCover_false {s : Nat}
    {P B U : Finset (Finset (Fin s))} {S : Finset (Fin s)}
    {crit : Finset (Fin s → Fin 3)} {k : Nat}
    {cands : List (Finset (Fin s))}
    {reqs : List (Erdos1011RainbowReq s)}
    (hdom : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J)
    (hB : B ⊆ U)
    (hS : Erdos1011.supportTightUnion P B ⊆ S)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcrit : ∀ c ∈ crit, Erdos1011Critical U S c)
    (hrainbow : ∀ c ∈ crit, ∃ J ∈ B, Erdos1011Rainbow c J)
    (hcands : ∀ J ∈ U, J ∈ cands)
    (hreqs : ∀ q ∈ reqs,
      (∃ v, q = Sum.inl v ∧ v ∉ S) ∨
        (∃ c, q = Sum.inr c ∧ c ∈ crit))
    (hcheck : erdos1011CanCover cands k reqs = false) :
    k + 1 ≤ Erdos1011.Packing.slack P B := by
  obtain ⟨F, hF, hcard⟩ := erdos1011_exists_rainbowCover_card_le_slack
    hdom hB hS hcov hcrit hrainbow
  by_contra hlt
  have hFk : F.card ≤ k := by omega
  have htrue := erdos1011_canCover_of_forall_req k F reqs
    (fun J hJF => hcands J (hF.1 hJF)) hFk (by
      intro q hq
      rcases hreqs q hq with ⟨v, rfl, hvS⟩ | ⟨c, rfl, hc⟩
      · obtain ⟨J, hJF, hvJ⟩ := hF.2.2.1 v hvS
        exact ⟨J, hJF, hvJ⟩
      · obtain ⟨J, hJF, hr⟩ := hF.2.2.2 c hc
        exact ⟨J, hJF, hr⟩)
  rw [hcheck] at htrue
  exact Bool.false_ne_true htrue

/- 가격 다리와의 결합: 행 값 상한의 t(R)을 min|F|로 잡으면
coverage + rainbow만으로 slack 가정이 채워진다. -/

/-- rainbow slack 형태의 가격 보조정리: B가 전체를 덮고 모든
채색(cols)에 rainbow B 원소가 있으며, 타이트 합집합 R마다 행
값이 2(q + min|F|(R)) + 1 이하이면 surplus ≤ q.
cols는 잔여 그래프의 proper 3-채색 목록이고, rainbow 가정은
vendored rich_pull_A/B의 결론 형태다. -/
theorem erdos1011_supportSurplus_le_of_values_rainbow {s q : Nat}
    {A B U : Finset (Finset (Fin s))}
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (cols : Finset (Fin s → Fin 3))
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hrainbow : ∀ c ∈ cols, ∃ J ∈ B, Erdos1011Rainbow c J)
    (cert : ∀ R J, J ∈ U → J ⊆ R →
      ∃ a b, Erdos1011.Packing.Uniform.value U R J a b ≤
        2 * (q + erdos1011MinRainbowCover U R
          (erdos1011CriticalColourings U R cols)) + 1) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply erdos1011_supportSurplus_le_of_values_slack hA hB hcompat
    (fun R => erdos1011MinRainbowCover U R
      (erdos1011CriticalColourings U R cols))
  · intro P _ hdom _
    apply erdos1011_minRainbowCover_le_slack hdom hB le_rfl hcov
    · intro c hc
      exact (erdos1011_mem_criticalColourings.mp hc).2
    · intro c hc
      exact hrainbow c (erdos1011_mem_criticalColourings.mp hc).1
  · exact cert

/- 정의가 공허하지 않음을 보이는 작은 예: s=3, U={univ}, S=∅,
critical 채색은 항등 채색 하나면 min|F| = 1. -/
theorem erdos1011_minRainbowCover_example :
    erdos1011MinRainbowCover {Finset.univ} (∅ : Finset (Fin 3))
        {fun v : Fin 3 => v} = 1 := by
  have hcover : Erdos1011RainbowCover {Finset.univ}
      (∅ : Finset (Fin 3)) {fun v : Fin 3 => v} {Finset.univ} := by
    refine ⟨Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro J hJ
      rw [Finset.mem_singleton] at hJ
      subst hJ
      intro hsub
      have h0 : (0 : Fin 3) ∈ (∅ : Finset (Fin 3)) :=
        hsub (Finset.mem_univ 0)
      simp at h0
    · intro v _
      exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩
    · intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      refine ⟨Finset.univ, Finset.mem_singleton_self _, ?_⟩
      intro d
      exact ⟨d, Finset.mem_univ d, rfl⟩
  apply le_antisymm
  · have h := erdos1011_minRainbowCover_le_of_cover hcover
    simpa using h
  · apply erdos1011_le_minRainbowCover_of_forall_cover hcover
    intro F hF
    obtain ⟨J, hJF, -⟩ := hF.2.2.1 0 (by simp)
    exact Finset.card_pos.mpr ⟨J, hJF⟩

/- 검사기가 실제로 평가됨을 보이는 작은 예: 후보 {0,1}, {1,2}로는
요구사항 0, 2를 1개로 못 덮고 2개로는 덮는다. -/
example : erdos1011CanCover
    ([{0, 1}, {1, 2}] : List (Finset (Fin 3))) 1
    [Sum.inl 0, Sum.inl 2] = false := by decide

example : erdos1011CanCover
    ([{0, 1}, {1, 2}] : List (Finset (Fin 3))) 2
    [Sum.inl 0, Sum.inl 2] = true := by decide
