import ProofLab.Erdos1011PriceBridge
import ProofLab.Erdos1011Pricing10Common
import BinomialPacking

/- Erdős #1011, universe 가격 검사 + 나쁜 행 hit 인프라 (2026-12-20).

n=45,44 인증서 연결용이다. 잔여 그래프 K가 라벨링된 홀수
사이클 Cℓ를 포함하면 지지집합 족 A,B는 universe
U0 = Cℓ + 고립 외곽의 독립집합족 안에 들어간다. coverage
(pulled B 족이 잔여 정점 전체를 덮음)가 있으면 refined 가격
bound가 성립한다: full 행 값 ≤ 2q+1, 비-full 행 값 ≤ 2q+3이면
surplus ≤ q (`erdos1011_supportSurplus_le_of_mask_rows_coverage`).

가격은 (|R|,|J|) 크기별 표로 준다. universe 행 검사는
나쁜 행 목록 bad를 제외하고 전부 bound 이하임을 배치
decide +kernel로 검사한다 (완전성). 나쁜 행은 K의 추가 간선
집합 E가 기여 지지집합을 제거해 bound 아래로 내리는지를
hit 검사로 확인한다. E는 외곽 간선 하나, 외곽 간선 k개 등
경우마다 다르다. 모델 족은 U0에서 E의 간선을 포함하는
지지집합을 제거한 목록이다.

행 계산은 코드 목록(i*32+2|i|)으로 최적화한
`erdos1011RowCodes`를 쓰며, 원래 행 값과 같음을 증명한다
(s=10용으로 만든 residue10 최적화를 일반화).
-/

open SimpleGraph

/-- refined 가격 bound: full 행 2q+1, 비-full 행 2q+3. -/
def erdos1011Bound (s q r : Nat) : Nat :=
  if r = 2 ^ s - 1 then 2 * q + 1 else 2 * q + 3

/-- 코드 목록으로 계산한 행 값. -/
def erdos1011RowCodes (codes : List Nat) (r j a b : Nat) : Nat :=
  let out := erdos1011Outside r j
  erdos1011Weight16 j * (b + a * erdos1011Weight16 out) +
    codes.foldl (fun acc c => acc + erdos1011Residue10 r j out a b c) 0

theorem erdos1011_rowCodes_eq {U : List Nat} {r j a b : Nat}
    (hU : ∀ i ∈ U, i < 1024) (hjr : j &&& r = j) :
    erdos1011RowCodes (U.map fun i => i * 32 + 2 * erdos1011Weight16 i)
        r j a b =
      erdos1011Row U r j a b := by
  unfold erdos1011RowCodes erdos1011Row
  simp only []
  rw [erdos1011_foldl_map_code]
  congr 1
  exact erdos1011_foldl_congr
    (fun i hi => erdos1011_residue10_eq (hU i hi) hjr) 0

/-- 크기 등급 기준 bound. -/
def erdos1011BoundSize (s q rs : Nat) : Nat :=
  if rs = s then 2 * q + 1 else 2 * q + 3

/-- universe 완전성 검사 (r 구간 배치): 검사 대상 크기 등급
classes에 든 행 중 나쁜 행이 아닌 행은 universe 행 값이
bound 이하이다. 등급 밖 행은 이항 행 bound로 처리한다.
가격은 크기별 표이다. -/
def erdos1011CheckUnivRange (U codes : List Nat)
    (prices : Nat → Nat → Nat × Nat) (s q : Nat)
    (classes bad : List (Nat × Nat)) (lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let r := lo + i
    U.all fun j => (j &&& r) != j ||
      (erdos1011W10 r, erdos1011W10 j) ∉ classes ||
      (r, j) ∈ bad ||
      decide (erdos1011RowCodes codes r j
        (prices (erdos1011W10 r) (erdos1011W10 j)).1
        (prices (erdos1011W10 r) (erdos1011W10 j)).2 ≤
        erdos1011Bound s q r)

theorem erdos1011_complete_of_univCheck {U codes : List Nat}
    {prices : Nat → Nat → Nat × Nat} {s q lo count r j : Nat}
    {classes bad : List (Nat × Nat)}
    (hcodes : codes = U.map fun i => i * 32 + 2 * erdos1011Weight16 i)
    (hU : ∀ i ∈ U, i < 1024)
    (h : erdos1011CheckUnivRange U codes prices s q classes bad
      lo count = true)
    (hr : lo ≤ r ∧ r < lo + count) (hr1024 : r < 1024)
    (hj : j ∈ U) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉ classes ∨
    (r, j) ∈ bad ∨
      erdos1011Row U r j
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 ≤
        erdos1011Bound s q r := by
  have h1 := erdos1011_all_true h
    (x := r - lo) (List.mem_range.mpr (by omega))
  have h2 := erdos1011_all_true h1 hj
  rw [show lo + (r - lo) = r by omega, hjr] at h2
  simp only [bne_self_eq_false, Bool.false_or] at h2
  rw [erdos1011_w10_eq hr1024, erdos1011_w10_eq (hU j hj)] at h2
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | hrow
  · rw [Bool.or_eq_true] at h2
    rcases h2 with hclass | hbad
    · exact Or.inl (of_decide_eq_true hclass)
    · exact Or.inr (Or.inl (of_decide_eq_true hbad))
  · refine Or.inr (Or.inr ?_)
    have hrow' := of_decide_eq_true hrow
    rw [hcodes, erdos1011_rowCodes_eq hU hjr] at hrow'
    exact hrow'

/-- 지지집합 마스크 i가 간선 (x,y)를 포함하는가. -/
def erdos1011ContainsPair (i x y : Nat) : Bool :=
  i.testBit x && i.testBit y

/-- 추가 간선 집합 E의 간선을 포함하지 않는 지지집합만 남긴 목록. -/
def erdos1011FilterEdges (U : List Nat) (E : List (Nat × Nat)) :
    List Nat :=
  U.filter fun i => E.all fun p => !erdos1011ContainsPair i p.1 p.2

/-- 나쁜 행 데이터 계산식: 행 값과 양의 기여분 목록. -/
def erdos1011BadDataOf (U : List Nat)
    (prices : Nat → Nat → Nat × Nat) (bad : List (Nat × Nat)) :
    List (Nat × Nat × Nat × List (Nat × Nat)) :=
  bad.map fun p =>
    (p.1, p.2,
      erdos1011Row U p.1 p.2
        (prices (erdos1011Weight16 p.1) (erdos1011Weight16 p.2)).1
        (prices (erdos1011Weight16 p.1) (erdos1011Weight16 p.2)).2,
      (U.filter fun i => decide (0 < erdos1011Residue p.1 p.2
        (prices (erdos1011Weight16 p.1) (erdos1011Weight16 p.2)).1
        (prices (erdos1011Weight16 p.1) (erdos1011Weight16 p.2)).2 i)).map
        fun i => (i, erdos1011Residue p.1 p.2
          (prices (erdos1011Weight16 p.1) (erdos1011Weight16 p.2)).1
          (prices (erdos1011Weight16 p.1) (erdos1011Weight16 p.2)).2 i))

/-- hit 검사: 나쁜 행마다 J 자체가 제거되거나, 제거되는
기여분 합이 초과분을 덮는다. -/
def erdos1011HitDataCheck
    (data : List (Nat × Nat × Nat × List (Nat × Nat)))
    (s q : Nat) (E : List (Nat × Nat)) : Bool :=
  data.all fun d =>
    (E.any fun p => erdos1011ContainsPair d.2.1 p.1 p.2) ||
    decide (erdos1011Bound s q d.1 +
      ((d.2.2.2.filter fun ic =>
        E.any fun p => erdos1011ContainsPair ic.1 p.1 p.2).map
        Prod.snd).sum ≥ d.2.2.1)

theorem erdos1011_sum_filter_partition' (l : List Nat) (p : Nat → Bool)
    (f : Nat → Nat) :
    ((l.filter p).map f).sum + ((l.filter fun i => !p i).map f).sum =
      (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- 제거되는 기여분 합은 제거되는 지지집합 전체의 기여분 합 이하. -/
theorem erdos1011_contrib_removed_le {U : List Nat} {r j a b : Nat}
    {E : List (Nat × Nat)} :
    ((((U.filter fun i => decide (0 < erdos1011Residue r j a b i)).map
        fun i => (i, erdos1011Residue r j a b i)).filter
      fun ic => E.any fun p => erdos1011ContainsPair ic.1 p.1 p.2).map
        Prod.snd).sum ≤
    ((U.filter fun i =>
        E.any fun p => erdos1011ContainsPair i p.1 p.2).map
      (erdos1011Residue r j a b)).sum := by
  induction U with
  | nil => simp
  | cons i U ih =>
    cases hp : decide (0 < erdos1011Residue r j a b i) <;>
      cases ha : (E.any fun p =>
        erdos1011ContainsPair i p.1 p.2) <;>
      simp [hp, ha] <;> omega

theorem erdos1011_not_all_contains (E : List (Nat × Nat)) (i : Nat) :
    (!(E.all fun p => !erdos1011ContainsPair i p.1 p.2)) =
      E.any fun p => erdos1011ContainsPair i p.1 p.2 := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_and,
      Bool.not_not]
    rw [ih]

/-- 완전성 + hit 검사에서 모델 족 행 인증서. -/
theorem erdos1011_row_cert_of_complete_hit {s q α : Nat} {U : List Nat}
    {prices : Nat → Nat → Nat × Nat}
    {classes bad : List (Nat × Nat)}
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {E : List (Nat × Nat)}
    (hnodup : U.Nodup) (hu : ∀ i ∈ U, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hα : ∀ i ∈ U, erdos1011Weight16 i ≤ α)
    (hU0 : ∀ i ∈ U, i ≠ 0)
    (hbinom : ∀ rs js : Nat, rs ≤ s → 1 ≤ js → js ≤ rs →
      (rs, js) ∉ classes →
      Erdos1011.Packing.Uniform.binomialRow s α rs js
        (prices rs js).1 (prices rs js).2 ≤
        erdos1011BoundSize s q rs)
    (hdata : data = erdos1011BadDataOf U prices bad)
    (hcomplete : ∀ r j, r < 2 ^ s → j ∈ U → j &&& r = j →
      (erdos1011Weight16 r, erdos1011Weight16 j) ∉ classes ∨
      (r, j) ∈ bad ∨
        erdos1011Row U r j
          (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
          (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 ≤
          erdos1011Bound s q r)
    (hhit : erdos1011HitDataCheck data s q E = true)
    {r j : Nat} (hr : r < 2 ^ s) (hj : j ∈ erdos1011FilterEdges U E)
    (hjr : j &&& r = j) :
    ∃ a b, erdos1011Row (erdos1011FilterEdges U E) r j a b ≤
      erdos1011Bound s q r := by
  refine ⟨(prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1,
    (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2, ?_⟩
  set a := (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1 with ha_def
  set b := (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 with hb_def
  have hjU : j ∈ U := List.Sublist.mem hj List.filter_sublist
  have hrow_le : erdos1011Row (erdos1011FilterEdges U E) r j a b ≤
      erdos1011Row U r j a b :=
    erdos1011_row_le_of_sublist List.filter_sublist r j a b
  rcases hcomplete r j hr hjU hjr with hclass | hbad | huniv
  · -- 검사 등급 밖: 이항 행 bound
    have hjlt : j < 2 ^ s := hu j hjU
    have hval := erdos1011_value_eq_row hnodup hu hw hr hjlt a b
    have hle := Erdos1011.Packing.Uniform.value_le_binomialRow
      (erdos1011DecodeFamily s U.toFinset)
      (erdos1011Decode s r) (erdos1011Decode s j)
      ((erdos1011_decode_subset_iff hjlt hr).mpr hjr) a b
      (fun I hI => by
        obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hI
        have hi : i ∈ U := List.mem_toFinset.mp hiF
        rw [← hw i (hu i hi)]
        exact hα i hi)
    rw [hval, ← hw r hr, ← hw j hjlt] at hle
    have hrs : erdos1011Weight16 r ≤ s := by
      rw [hw r hr]
      have := Finset.card_le_univ (erdos1011Decode s r)
      simpa using this
    have hjs : erdos1011Weight16 j ≤ erdos1011Weight16 r := by
      rw [hw r hr, hw j hjlt]
      exact Finset.card_le_card
        ((erdos1011_decode_subset_iff hjlt hr).mpr hjr)
    have hjpos : 1 ≤ erdos1011Weight16 j := by
      rw [hw j hjlt]
      have hne : (erdos1011Decode s j).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have : j = 0 := by
          have h1 : erdos1011Decode s j = erdos1011Decode s 0 := by
            rw [h]
            ext v
            simp [erdos1011Decode]
          have h2 := erdos1011_decode_inj hjlt (by positivity) h1
          exact h2
        exact hU0 j hjU this
      exact Finset.Nonempty.card_pos hne
    have hbound := hbinom _ _ hrs hjpos hjs hclass
    rw [← ha_def, ← hb_def] at hbound
    have hbound_eq : erdos1011BoundSize s q (erdos1011Weight16 r) =
        erdos1011Bound s q r := by
      unfold erdos1011BoundSize erdos1011Bound
      by_cases hfull : r = 2 ^ s - 1
      · have : erdos1011Weight16 r = s := by
          rw [hw r hr,
            (erdos1011_decode_eq_univ_iff hr).mpr hfull]
          simp
        rw [if_pos this, if_pos hfull]
      · have : erdos1011Weight16 r ≠ s := by
          intro h
          apply hfull
          apply (erdos1011_decode_eq_univ_iff hr).mp
          apply Finset.eq_univ_of_card
          rw [← hw r hr, h]
          simp
        rw [if_neg this, if_neg hfull]
    omega
  · -- 나쁜 행: hit 검사 적용
    have hentry : (r, j,
        erdos1011Row U r j a b,
        (U.filter fun i => decide (0 < erdos1011Residue r j a b i)).map
          fun i => (i, erdos1011Residue r j a b i)) ∈ data := by
      rw [hdata]
      unfold erdos1011BadDataOf
      exact List.mem_map_of_mem hbad
    have hhit' := erdos1011_all_true hhit hentry
    rw [Bool.or_eq_true] at hhit'
    rcases hhit' with hJ | hsum
    · -- J가 E 간선을 포함하면 모델 족에 있을 수 없다
      obtain ⟨p, hpE, hpJ⟩ := erdos1011_any_true hJ
      have hjf : (E.all fun p => !erdos1011ContainsPair j p.1 p.2) =
          true := by
        have := List.mem_filter.mp hj
        exact this.2
      have hall := erdos1011_all_true hjf hpE
      rw [hpJ] at hall
      exact absurd hall (by decide)
    · have hsum' : erdos1011Row U r j a b ≤
          erdos1011Bound s q r +
            ((((U.filter fun i =>
                decide (0 < erdos1011Residue r j a b i)).map
              fun i => (i, erdos1011Residue r j a b i)).filter
            fun ic => E.any fun p =>
              erdos1011ContainsPair ic.1 p.1 p.2).map Prod.snd).sum :=
        of_decide_eq_true hsum
      have hcontrib := erdos1011_contrib_removed_le
        (U := U) (r := r) (j := j) (a := a) (b := b) (E := E)
      -- 행 값 분해: universe = 모델 + 제거분
      have hpart := erdos1011_sum_filter_partition' U
        (fun i => E.all fun p => !erdos1011ContainsPair i p.1 p.2)
        (erdos1011Residue r j a b)
      have hremoved_eq :
          (U.filter fun i => !(E.all fun p =>
              !erdos1011ContainsPair i p.1 p.2)) =
            U.filter fun i =>
              E.any fun p => erdos1011ContainsPair i p.1 p.2 := by
        apply List.filter_congr
        intro i _
        exact erdos1011_not_all_contains E i
      rw [hremoved_eq] at hpart
      rw [erdos1011_row_eq] at hsum'
      rw [erdos1011_row_eq]
      unfold erdos1011FilterEdges
      omega
  · rw [← ha_def, ← hb_def] at huniv
    omega

/-- 행 인증서 + coverage에서 surplus bound. -/
theorem erdos1011_surplus_le_of_row_cert {s q : Nat} {u : List Nat}
    {A B : Finset (Finset (Fin s))}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hA : A ⊆ erdos1011DecodeFamily s u.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily s u.toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b ≤ erdos1011Bound s q r) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply erdos1011_supportSurplus_le_of_mask_rows_coverage hnodup hu hw
    hA hB hcompat hcov
  intro r j hr hj hjr
  obtain ⟨a, b, hab⟩ := hcert r j hr hj hjr
  refine ⟨a, b, ?_⟩
  unfold erdos1011Bound at hab
  exact hab

#print axioms erdos1011_row_cert_of_complete_hit
#print axioms erdos1011_surplus_le_of_row_cert

/-- 간선 쌍 목록에서 마스크가 선택한 간선들. -/
def erdos1011EdgesOfMask (P : List (Nat × Nat)) (m : Nat) :
    List (Nat × Nat) :=
  (List.range P.length).filterMap fun i =>
    if m.testBit i then P[i]? else none

/-- 마스크 구간 hit 검사: 외곽 간선이 k개 이상인 마스크 전부. -/
def erdos1011CheckHitMaskRange
    (data : List (Nat × Nat × Nat × List (Nat × Nat)))
    (s q : Nat) (P : List (Nat × Nat)) (k lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let m := lo + i
    !(k ≤ erdos1011Weight16 m) ||
      erdos1011HitDataCheck data s q (erdos1011EdgesOfMask P m)

theorem erdos1011_hit_of_maskCheck
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q k lo count m : Nat} {P : List (Nat × Nat)}
    (h : erdos1011CheckHitMaskRange data s q P k lo count = true)
    (hm : lo ≤ m ∧ m < lo + count) (hk : k ≤ erdos1011Weight16 m) :
    erdos1011HitDataCheck data s q (erdos1011EdgesOfMask P m) =
      true := by
  have h1 := erdos1011_all_true h
    (x := m - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (m - lo) = m by omega] at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with hnot | hhit
  · have hdec : decide (k ≤ erdos1011Weight16 m) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      rw [h] at hnot
      exact Bool.false_ne_true hnot
    exact absurd hk (of_decide_eq_false hdec)
  · exact hhit

/-- 18비트 마스크의 popcount (s=8 후보 간선 18개용). -/
def erdos1011Popcount18 (m : Nat) : Nat :=
  erdos1011Weight16 (m &&& 65535) + erdos1011Weight16 (m >>> 16)

/-- 마스크 구간 hit 검사 (삼각형 금지 마스크 조건 포함, s=8용). -/
def erdos1011CheckHitMaskTriRange
    (data : List (Nat × Nat × Nat × List (Nat × Nat)))
    (s q : Nat) (P : List (Nat × Nat)) (good : Nat → Bool)
    (k lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let m := lo + i
    !(erdos1011Popcount18 m == k && good m) ||
      erdos1011HitDataCheck data s q (erdos1011EdgesOfMask P m)

theorem erdos1011_hit_of_maskTriCheck
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q k lo count m : Nat} {P : List (Nat × Nat)}
    {good : Nat → Bool}
    (h : erdos1011CheckHitMaskTriRange data s q P good k
      lo count = true)
    (hm : lo ≤ m ∧ m < lo + count)
    (hk : erdos1011Popcount18 m = k)
    (htri : good m = true) :
    erdos1011HitDataCheck data s q (erdos1011EdgesOfMask P m) =
      true := by
  have h1 := erdos1011_all_true h
    (x := m - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (m - lo) = m by omega] at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with hnot | hhit
  · simp [hk, htri] at hnot
  · exact hhit

/-- 배정 코드에서 t번째 외곽 정점의 사이클 이웃 마스크.
opts는 허용 마스크 목록, 코드는 opts.length 진법 수이다. -/
def erdos1011AssignMask (opts : List Nat) (code t : Nat) : Nat :=
  opts[code / opts.length ^ t % opts.length]?.getD 0

/-- 배정 코드가 정하는 교차 간선 목록 (사이클 정점, 외곽 정점). -/
def erdos1011AssignEdges (opts : List Nat) (ell extCount code : Nat) :
    List (Nat × Nat) :=
  (List.range extCount).flatMap fun t =>
    (List.range ell).filterMap fun v =>
      if (erdos1011AssignMask opts code t).testBit v then
        some (v, ell + t)
      else none

/-- 배정 코드의 교차 간선 수 (마스크 가중치 합). -/
def erdos1011AssignWeight (opts : List Nat) (extCount code : Nat) :
    Nat :=
  ((List.range extCount).map fun t =>
    erdos1011Weight16 (erdos1011AssignMask opts code t)).sum

/-- 배정 구간 hit 검사: 교차 간선이 threshold개 이상인 배정 전부. -/
def erdos1011CheckAssignRange
    (data : List (Nat × Nat × Nat × List (Nat × Nat)))
    (s q : Nat) (opts : List Nat) (ell extCount threshold lo count :
      Nat) : Bool :=
  (List.range count).all fun i =>
    let code := lo + i
    !(threshold ≤ erdos1011AssignWeight opts extCount code) ||
      erdos1011HitDataCheck data s q
        (erdos1011AssignEdges opts ell extCount code)

theorem erdos1011_hit_of_assignCheck
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q ell extCount threshold lo count code : Nat}
    {opts : List Nat}
    (h : erdos1011CheckAssignRange data s q opts ell extCount
      threshold lo count = true)
    (hm : lo ≤ code ∧ code < lo + count)
    (hk : threshold ≤ erdos1011AssignWeight opts extCount code) :
    erdos1011HitDataCheck data s q
      (erdos1011AssignEdges opts ell extCount code) = true := by
  have h1 := erdos1011_all_true h
    (x := code - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (code - lo) = code by omega] at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with hnot | hhit
  · have hdec : decide (threshold ≤
        erdos1011AssignWeight opts extCount code) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      rw [h] at hnot
      exact Bool.false_ne_true hnot
    exact absurd hk (of_decide_eq_false hdec)
  · exact hhit

/-- Finset.range 합을 List 합으로 (커널 decide 가속용). -/
theorem erdos1011_finset_sum_range_eq_list (f : Nat → Nat) (n : Nat) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
      List.sum_append]
    simp [add_comm]

/-- binomialRow의 List 버전 (커널 decide 가속용). -/
def erdos1011BinomFast (s α r j a b : Nat) : Nat :=
  j * (b + a * (r - j)) +
    ((List.range (s - r + 1)).map fun o =>
      (s - r).choose o *
        ((List.range (r - j + 1)).map fun d =>
          (r - j).choose d *
            ((List.range (j + 1)).map fun k =>
              j.choose k *
                Erdos1011.Packing.Uniform.patternExcess
                  α a b o d k).sum).sum).sum

theorem erdos1011_binomialRow_eq_fast (s α r j a b : Nat) :
    Erdos1011.Packing.Uniform.binomialRow s α r j a b =
      erdos1011BinomFast s α r j a b := by
  unfold Erdos1011.Packing.Uniform.binomialRow erdos1011BinomFast
  simp only [erdos1011_finset_sum_range_eq_list]

/-- 배정에 서로소인 마스크 쌍이 있는가. -/
def erdos1011AssignHasDisjoint (opts : List Nat) (extCount code :
    Nat) : Bool :=
  (List.range extCount).any fun i =>
    (List.range extCount).any fun j =>
      decide (i < j) &&
        (erdos1011AssignMask opts code i &&&
          erdos1011AssignMask opts code j) == 0

/-- 배정 구간 hit 검사 (서로소 쌍 존재 조건 포함). -/
def erdos1011CheckAssignDisjointRange
    (data : List (Nat × Nat × Nat × List (Nat × Nat)))
    (s q : Nat) (opts : List Nat) (ell extCount threshold lo count :
      Nat) : Bool :=
  (List.range count).all fun i =>
    let code := lo + i
    !(threshold ≤ erdos1011AssignWeight opts extCount code &&
      erdos1011AssignHasDisjoint opts extCount code) ||
      erdos1011HitDataCheck data s q
        (erdos1011AssignEdges opts ell extCount code)

theorem erdos1011_hit_of_assignDisjointCheck
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    {s q ell extCount threshold lo count code : Nat}
    {opts : List Nat}
    (h : erdos1011CheckAssignDisjointRange data s q opts ell extCount
      threshold lo count = true)
    (hm : lo ≤ code ∧ code < lo + count)
    (hk : threshold ≤ erdos1011AssignWeight opts extCount code)
    (hdisj : erdos1011AssignHasDisjoint opts extCount code = true) :
    erdos1011HitDataCheck data s q
      (erdos1011AssignEdges opts ell extCount code) = true := by
  have h1 := erdos1011_all_true h
    (x := code - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (code - lo) = code by omega] at h1
  rw [Bool.or_eq_true] at h1
  rcases h1 with hnot | hhit
  · simp [hk, hdisj] at hnot
  · exact hhit
