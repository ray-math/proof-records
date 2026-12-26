import ProofLab.Erdos1011Surplus
import UniformPacking
import PackingMasks
import PackingSurplus

/- Erdős #1011 가격 보조정리 다리 (2026-12-20).

빠진 연결 2번: 우리 마스크 행 값 결론
(`erdos1011_exists_price_of_checkRange`, `..._of_badRows`,
모델별 `erdos1011_exists_price8_model` 등: 모든 타이트 합집합
마스크 r과 지지집합 마스크 j ⊆ r에 대해 행 값 < 2(q+1)인
가격 쌍 존재)에서 surplus ≤ q로 가는 다리.

구조:
1. 마스크 ↔ Finset (Fin s) 번역: decode/encode와
   행 값 = vendored `Erdos1011.Packing.Uniform.value` 등식
   (`erdos1011_value_eq_row`). weight16이 실제 비트 수와
   같다는 가정 hw를 분리해 두고, s=8,9,10은 파일 끝에서
   decide +kernel로 discharge한다.
2. plain 형태: vendored
   `Erdos1011.Packing.Uniform.supportSurplus_le_of_values`를
   그대로 적용한다 (`erdos1011_supportSurplus_le_of_mask_rows`).
3. refined 형태 (coverage+slack+parity): vendored 증명을
   slack 하한 t(R)만큼 일반화한
   `erdos1011_supportSurplus_le_of_values_slack`
   (행 값 ≤ 2(q+t(R))+1, slack(P,B) ≥ t(타이트 합집합)
   이면 surplus ≤ q). coverage 따름정리는 t(전체)=0,
   t(비전체)=1인 경우로, full 행 ≤ 2q+1, 비-full 행
   ≤ 2q+3 (parity 개선 포함)이면 surplus ≤ q이다
   (n=44 coverage+slack, n=42 parity 형태).
   rainbow slack은 t를 나쁜 타이트 합집합마다의 slack
   하한으로 잡으면 이 일반형에 들어간다. 단 그 slack
   하한 자체(critical 채색·min|F|)의 증명은 여기 없다.
4. 마스크 족 A B : Finset Nat 버전: DegreeCompatible과
   coverage를 번역하고 결론을 우리 `erdos1011Surplus ≤ q`
   (Int)로 돌려준다.

아직 없는 것: 모델 열거·행 검사 자체(기존 Pricing 파일들),
rainbow slack 하한, structured/Farkas 케이스의 배정 접합,
축소 인프라와의 접합. 목록은 notes/erdos1011.md 참조.
-/

/-- 마스크를 잔여 정점 집합으로 읽는다 (비트 v = 정점 v 포함). -/
def erdos1011Decode (s m : Nat) : Finset (Fin s) :=
  Finset.univ.filter fun v => m.testBit v.val = true

theorem erdos1011_mem_decode {s m : Nat} {v : Fin s} :
    v ∈ erdos1011Decode s m ↔ m.testBit v.val = true := by
  simp [erdos1011Decode]

/-- 정점 집합의 마스크 (vendored Mask.equiv의 값). -/
noncomputable def erdos1011Encode (s : Nat) (I : Finset (Fin s)) : Nat :=
  (Erdos1011.Packing.Mask.equiv s I).val

theorem erdos1011_encode_lt (s : Nat) (I : Finset (Fin s)) :
    erdos1011Encode s I < 2 ^ s :=
  (Erdos1011.Packing.Mask.equiv s I).isLt

theorem erdos1011_testBit_encode {s : Nat} (I : Finset (Fin s)) (v : Fin s) :
    (erdos1011Encode s I).testBit v.val = decide (v ∈ I) := by
  have h := Erdos1011.Packing.Mask.mem_decode
    (m := Erdos1011.Packing.Mask.equiv s I) (i := v)
  rw [Erdos1011.Packing.Mask.decode_equiv] at h
  by_cases hv : v ∈ I
  · simp [erdos1011Encode, hv, h.mp hv]
  · have hb : (erdos1011Encode s I).testBit v.val = false := by
      cases hb : (erdos1011Encode s I).testBit v.val with
      | false => rfl
      | true => exact absurd (h.mpr hb) hv
    simp [hv, hb]

theorem erdos1011_decode_encode {s : Nat} (I : Finset (Fin s)) :
    erdos1011Decode s (erdos1011Encode s I) = I := by
  ext v
  simp [erdos1011_mem_decode, erdos1011_testBit_encode]

theorem erdos1011_encode_decode {s m : Nat} (hm : m < 2 ^ s) :
    erdos1011Encode s (erdos1011Decode s m) = m := by
  have hdecode : erdos1011Decode s m =
      Erdos1011.Packing.Mask.decode ⟨m, hm⟩ := by
    ext v
    simp [erdos1011_mem_decode, Erdos1011.Packing.Mask.mem_decode]
  unfold erdos1011Encode
  rw [hdecode]
  exact congrArg Fin.val (Erdos1011.Packing.Mask.equiv_decode ⟨m, hm⟩)

theorem erdos1011_decode_inj {s i j : Nat} (hi : i < 2 ^ s) (hj : j < 2 ^ s)
    (h : erdos1011Decode s i = erdos1011Decode s j) : i = j := by
  rw [← erdos1011_encode_decode hi, ← erdos1011_encode_decode hj, h]

/-- 마스크 족을 정점 집합 족으로 읽는다. -/
def erdos1011DecodeFamily (s : Nat) (F : Finset Nat) :
    Finset (Finset (Fin s)) :=
  F.image (erdos1011Decode s)

theorem erdos1011_and_eq_zero_iff_disjoint {s i j : Nat}
    (hi : i < 2 ^ s) (_hj : j < 2 ^ s) :
    i &&& j = 0 ↔
      Disjoint (erdos1011Decode s i) (erdos1011Decode s j) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  constructor
  · intro h
    ext v
    simp only [Finset.mem_inter, erdos1011_mem_decode,
      Finset.notMem_empty, iff_false, not_and]
    intro hiv hjv
    have hbit : (i &&& j).testBit v.val = true := by
      rw [Nat.testBit_and, hiv, hjv]
      rfl
    rw [h] at hbit
    simp at hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < s
    · cases hiv : i.testBit k with
      | false => simp
      | true =>
        cases hjv : j.testBit k with
        | false => simp
        | true =>
          exfalso
          have hmem : (⟨k, hk⟩ : Fin s) ∈
              erdos1011Decode s i ∩ erdos1011Decode s j := by
            simp [erdos1011_mem_decode, hiv, hjv]
          rw [h] at hmem
          simp at hmem
    · have hiv : i.testBit k = false :=
        Nat.testBit_lt_two_pow
          (hi.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
            (Nat.le_of_not_lt hk)))
      simp [hiv]

theorem erdos1011_decode_subset_iff {s j r : Nat}
    (hj : j < 2 ^ s) (_hr : r < 2 ^ s) :
    erdos1011Decode s j ⊆ erdos1011Decode s r ↔ j &&& r = j := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < s
    · cases hjv : j.testBit k with
      | false => simp
      | true =>
        have hmem : (⟨k, hk⟩ : Fin s) ∈ erdos1011Decode s r :=
          h (by simp [erdos1011_mem_decode, hjv])
        simp only [erdos1011_mem_decode] at hmem
        simp [hmem]
    · have hjv : j.testBit k = false :=
        Nat.testBit_lt_two_pow
          (hj.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
            (Nat.le_of_not_lt hk)))
      simp [hjv]
  · intro h v hv
    simp only [erdos1011_mem_decode] at hv ⊢
    have hbit : (j &&& r).testBit v.val = true := by
      rw [h]
      exact hv
    rw [Nat.testBit_and] at hbit
    cases hrv : r.testBit v.val with
    | true => rfl
    | false => simp [hrv] at hbit

theorem erdos1011_decode_and (s i j : Nat) :
    erdos1011Decode s (i &&& j) =
      erdos1011Decode s i ∩ erdos1011Decode s j := by
  ext v
  simp [erdos1011_mem_decode, Nat.testBit_and]

theorem erdos1011_decode_outside (s r j : Nat) :
    erdos1011Decode s (erdos1011Outside r j) =
      erdos1011Decode s r \ erdos1011Decode s j := by
  ext v
  simp only [erdos1011_mem_decode, Finset.mem_sdiff]
  cases hrv : r.testBit v.val <;> cases hjv : j.testBit v.val <;>
    simp [erdos1011Outside, Nat.testBit_xor, Nat.testBit_and, hrv, hjv]

theorem erdos1011_outside_lt {s r j : Nat}
    (hr : r < 2 ^ s) (hj : j < 2 ^ s) :
    erdos1011Outside r j < 2 ^ s :=
  Nat.xor_lt_two_pow hr (Nat.and_lt_two_pow _ hj)

theorem erdos1011_encode_univ (s : Nat) :
    erdos1011Encode s Finset.univ = 2 ^ s - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < s
  · have hbit : (erdos1011Encode s Finset.univ).testBit i = true := by
      have h := erdos1011_testBit_encode (I := Finset.univ) (v := ⟨i, hi⟩)
      simpa using h
    simp [hi, hbit]
  · have hlt : erdos1011Encode s Finset.univ < 2 ^ i :=
      (erdos1011_encode_lt s Finset.univ).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hi))
    simp [hi, Nat.testBit_lt_two_pow hlt]

theorem erdos1011_decode_eq_univ_iff {s r : Nat} (hr : r < 2 ^ s) :
    erdos1011Decode s r = Finset.univ ↔ r = 2 ^ s - 1 := by
  constructor
  · intro h
    have h1 : r = erdos1011Encode s Finset.univ := by
      rw [← h, erdos1011_encode_decode hr]
    rw [h1, erdos1011_encode_univ]
  · intro h
    rw [h, ← erdos1011_encode_univ, erdos1011_decode_encode]

/- 행 값 = value 등식. hw는 weight16이 s비트 마스크의
실제 비트 수라는 가정이다 (s=8,9,10은 파일 끝에서 discharge). -/

theorem erdos1011_excess_decode_eq_residue {s r j i : Nat}
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hr : r < 2 ^ s) (hj : j < 2 ^ s) (hi : i < 2 ^ s) (a b : Nat) :
    Erdos1011.Packing.Uniform.excess
        (erdos1011Decode s r) (erdos1011Decode s j)
        (erdos1011Decode s i) a b =
      erdos1011Residue r j a b i := by
  unfold Erdos1011.Packing.Uniform.excess erdos1011Residue
  by_cases hdis : Disjoint (erdos1011Decode s i) (erdos1011Decode s r)
  · have h0 : i &&& r = 0 :=
      (erdos1011_and_eq_zero_iff_disjoint hi hr).mpr hdis
    simp [hdis, h0]
  · have hne : i &&& r ≠ 0 := fun h =>
      hdis ((erdos1011_and_eq_zero_iff_disjoint hi hr).mp h)
    by_cases hdj : Disjoint (erdos1011Decode s i) (erdos1011Decode s j)
    · have h0 : i &&& j = 0 :=
        (erdos1011_and_eq_zero_iff_disjoint hi hj).mpr hdj
      simp only [hdis, ite_false, hne, hdj, ite_true, h0]
      rw [← hw i hi, ← erdos1011_decode_outside, ← erdos1011_decode_and,
        ← hw (i &&& erdos1011Outside r j)
          (Nat.and_lt_two_pow _ (erdos1011_outside_lt hr hj))]
    · have hnej : i &&& j ≠ 0 := fun h =>
        hdj ((erdos1011_and_eq_zero_iff_disjoint hi hj).mp h)
      simp only [hdis, ite_false, hne, hdj, hnej]
      rw [← hw i hi, ← erdos1011_decode_outside, ← erdos1011_decode_and,
        ← hw (i &&& erdos1011Outside r j)
          (Nat.and_lt_two_pow _ (erdos1011_outside_lt hr hj))]

/-- 마스크 행 값은 decode한 universe의 vendored value와 같다. -/
theorem erdos1011_value_eq_row {s : Nat} {u : List Nat}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    {r j : Nat} (hr : r < 2 ^ s) (hj : j < 2 ^ s) (a b : Nat) :
    Erdos1011.Packing.Uniform.value
        (erdos1011DecodeFamily s u.toFinset)
        (erdos1011Decode s r) (erdos1011Decode s j) a b =
      erdos1011Row u r j a b := by
  unfold Erdos1011.Packing.Uniform.value
  rw [erdos1011_row_eq]
  have hsum :
      (∑ I ∈ erdos1011DecodeFamily s u.toFinset,
          Erdos1011.Packing.Uniform.excess
            (erdos1011Decode s r) (erdos1011Decode s j) I a b) =
        (u.map (erdos1011Residue r j a b)).sum := by
    unfold erdos1011DecodeFamily
    rw [Finset.sum_image]
    · rw [← List.sum_toFinset _ hnodup]
      apply Finset.sum_congr rfl
      intro i hi
      exact erdos1011_excess_decode_eq_residue hw hr hj
        (hu i (List.mem_toFinset.mp hi)) a b
    · intro x hx y hy hxy
      exact erdos1011_decode_inj
        (hu x (List.mem_toFinset.mp hx))
        (hu y (List.mem_toFinset.mp hy)) hxy
  rw [hsum, ← hw j hj, ← erdos1011_decode_outside,
    ← hw (erdos1011Outside r j) (erdos1011_outside_lt hr hj)]

/-- 마스크 행 인증서를 vendored value 인증서로 옮긴다.
bound는 타이트 합집합 R에 따라 달라질 수 있다 (refined 형태용). -/
theorem erdos1011_exists_value_of_rows {s : Nat} {u : List Nat}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    {bound : Finset (Fin s) → Nat}
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b ≤ bound (erdos1011Decode s r))
    {R J : Finset (Fin s)}
    (hJ : J ∈ erdos1011DecodeFamily s u.toFinset) (hJR : J ⊆ R) :
    ∃ a b, Erdos1011.Packing.Uniform.value
      (erdos1011DecodeFamily s u.toFinset) R J a b ≤ bound R := by
  obtain ⟨j, hjF, hjJ⟩ := Finset.mem_image.mp hJ
  have hj : j ∈ u := List.mem_toFinset.mp hjF
  have hjlt : j < 2 ^ s := hu j hj
  set r := erdos1011Encode s R with hrdef
  have hrlt : r < 2 ^ s := erdos1011_encode_lt s R
  have hdecode_r : erdos1011Decode s r = R := erdos1011_decode_encode R
  have hsub : j &&& r = j :=
    (erdos1011_decode_subset_iff hjlt hrlt).mp (by rw [hjJ, hdecode_r]; exact hJR)
  obtain ⟨a, b, hab⟩ := hcert r j hrlt hj hsub
  rw [hdecode_r] at hab
  refine ⟨a, b, ?_⟩
  have hval := erdos1011_value_eq_row hnodup hu hw hrlt hjlt a b
  rw [hdecode_r, hjJ] at hval
  rw [hval]
  exact hab

/- refined 가격 보조정리: vendored supportSurplus_le_of_values의
증명을 slack 하한만큼 일반화한 것. 내부 제약/가격 정의는
vendored 쪽이 private이라 같은 구조로 다시 적었다. -/

private def erdos1011Constraints {s : Nat} (R J : Finset (Fin s)) :
    Finset (Option (Fin s)) :=
  insert none ((R \ J).map Function.Embedding.some)

private def erdos1011Hit {s : Nat} (J I : Finset (Fin s)) :
    Option (Fin s) → Bool
  | none => decide (¬Disjoint I J)
  | some e => decide (e ∈ I)

private def erdos1011Price {s : Nat} (a b : Nat) : Option (Fin s) → Nat
  | none => b
  | some _ => a

private theorem erdos1011_charge_eq {s : Nat} (R J I : Finset (Fin s))
    (a b : Nat) :
    Erdos1011.Packing.charge (erdos1011Constraints R J)
        (erdos1011Hit J) (erdos1011Price a b) I =
      a * (I ∩ (R \ J)).card + if Disjoint I J then 0 else b := by
  unfold Erdos1011.Packing.charge erdos1011Constraints
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  simp [erdos1011Hit, erdos1011Price, Nat.mul_comm, Finset.inter_comm,
    Nat.add_comm]

/-- slack 일반형: 타이트 합집합이 R일 때 slack(P,B) ≥ t(R)이고
모든 행 값이 2(q+t(R))+1 이하면 surplus ≤ q.
t=0이면 plain 형태, t(전체)=0·t(비전체)=1이면
coverage+slack+parity 형태, t를 나쁜 합집합마다의 rainbow
slack 하한으로 잡으면 그 형태가 된다. -/
theorem erdos1011_supportSurplus_le_of_values_slack {s q : Nat}
    {A B U : Finset (Finset (Fin s))}
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (t : Finset (Fin s) → Nat)
    (hslack : ∀ P, P ⊆ A →
      (∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J) →
      (∀ I ∈ P, ∃ J ∈ B,
        Erdos1011.supportHits P J = J.card ∧ ¬Disjoint I J) →
      t (Erdos1011.supportTightUnion P B) ≤ Erdos1011.Packing.slack P B)
    (cert : ∀ R J, J ∈ U → J ⊆ R →
      ∃ a b, Erdos1011.Packing.Uniform.value U R J a b ≤
        2 * (q + t R) + 1) :
    Erdos1011.supportSurplus A B ≤ q := by
  obtain ⟨P, hP, hdom, hmin⟩ :=
    Erdos1011.exists_support_minimal_representative hcompat.2
  have hsurp :=
    Erdos1011.Packing.supportSurplus_le_weight_sub_slack hcompat hP hdom
  have htslack := hslack P hP hdom hmin
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp [Erdos1011.supportWeight] at hsurp
    omega
  let R := Erdos1011.supportTightUnion P B
  let T := Erdos1011.supportTightMembers P B
  obtain ⟨I, hI⟩ := hne
  obtain ⟨K, hKB, hK, -⟩ := hmin I hI
  have hT : T.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨hKB, hK⟩⟩
  obtain ⟨J, hJ, hmax⟩ := T.exists_max_image Finset.card hT
  obtain ⟨hJB, ht⟩ := Finset.mem_filter.mp hJ
  have hJR : J ⊆ R :=
    fun v hv => Erdos1011.mem_supportTightUnion_iff.mpr ⟨J, hJB, ht, hv⟩
  obtain ⟨a, b, hv⟩ := cert R J (hB hJB) hJR
  have hcap : ∀ x ∈ erdos1011Constraints R J,
      Erdos1011.Packing.hitCount P (erdos1011Hit J) x ≤ J.card := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hsing
    · exact (Erdos1011.Packing.hitCount_eq_supportHits P J).trans ht |>.le
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hsing
      obtain ⟨L, hLB, hL, hvL⟩ :=
        Erdos1011.mem_supportTightUnion_iff.mp (Finset.mem_sdiff.mp hv).1
      have hc := Erdos1011.Packing.singleton_capacity (P := P) (B := B)
        ⟨L, Finset.mem_filter.mpr ⟨hLB, hL⟩, hvL⟩
        (fun M hM _ => hmax M hM)
      simpa [Erdos1011.Packing.hitCount, erdos1011Hit] using hc
  have hw : Erdos1011.supportWeight P ≤ q + t R := by
    apply Erdos1011.Packing.weight_le_of_price Finset.card
      (erdos1011Hit J) (fun _ => J.card) (erdos1011Price a b) (q + t R)
      (Erdos1011.Packing.subset_items_meeting_tight_union
        (hP.trans hA) hmin) hcap
    have hcost :
        (∑ x ∈ erdos1011Constraints R J, J.card * erdos1011Price a b x) =
          J.card * (b + a * (R \ J).card) := by
      simp [erdos1011Constraints, erdos1011Price]
      ring
    have hv' : Erdos1011.Packing.Uniform.value U R J a b <
        2 * ((q + t R) + 1) := by omega
    simpa only [hcost, Finset.sum_filter, erdos1011_charge_eq,
      Erdos1011.Packing.Uniform.value, Erdos1011.Packing.Uniform.excess,
      ite_not] using hv'
  have htslack' : t R ≤ Erdos1011.Packing.slack P B := htslack
  omega

/-- coverage+slack+parity 형태: B가 잔여 정점 전체를 덮고
full 행 값 ≤ 2q+1, 비-full 행 값 ≤ 2q+3이면 surplus ≤ q.
비-full이면 coverage 때문에 non-tight B 원소가 있어
slack ≥ 1이고, 행 값 ≤ 2q+3은 weight(P) ≤ q+1을 준다. -/
theorem erdos1011_supportSurplus_le_of_values_coverage {s q : Nat}
    {A B U : Finset (Finset (Fin s))}
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (cert : ∀ R J, J ∈ U → J ⊆ R →
      ∃ a b, Erdos1011.Packing.Uniform.value U R J a b ≤
        if R = Finset.univ then 2 * q + 1 else 2 * q + 3) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply erdos1011_supportSurplus_le_of_values_slack hA hB hcompat
    (fun R => if R = Finset.univ then 0 else 1)
  · intro P _ hdom _
    by_cases hR : Erdos1011.supportTightUnion P B = Finset.univ
    · simp [hR]
    · obtain ⟨v, hv⟩ : ∃ v, v ∉ Erdos1011.supportTightUnion P B := by
        by_contra h
        have hall : ∀ v, v ∈ Erdos1011.supportTightUnion P B := fun v => by
          by_contra hv
          exact h ⟨v, hv⟩
        exact hR (Finset.eq_univ_of_forall hall)
      obtain ⟨J, hJB, hvJ⟩ := hcov v
      have hJnot : J ∉ Erdos1011.supportTightMembers P B := fun hJ =>
        hv (Erdos1011.mem_supportTightUnion_iff.mpr
          ⟨J, hJB, (Finset.mem_filter.mp hJ).2, hvJ⟩)
      have hpos :=
        Erdos1011.Packing.slack_pos_of_nontight hdom hJB hJnot
      simp only [hR, ite_false]
      omega
  · intro R J hJ hJR
    obtain ⟨a, b, hab⟩ := cert R J hJ hJR
    refine ⟨a, b, ?_⟩
    by_cases hR : R = Finset.univ <;> simp [hR] at hab ⊢ <;> omega

/- 마스크 행 인증서에서 surplus로: plain / refined / slack 일반형.
A B는 정점 집합 족, u는 모델 독립집합 마스크 목록이다.
기존 행 결론(erdos1011_exists_price8_model 등)이 정확히
hcert 가정을 준다. -/

/-- plain 형태: 행 값 < 2(q+1)이면 surplus ≤ q.
vendored supportSurplus_le_of_values를 그대로 쓴다. -/
theorem erdos1011_supportSurplus_le_of_mask_rows {s q : Nat}
    {u : List Nat} {A B : Finset (Finset (Fin s))}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hA : A ⊆ erdos1011DecodeFamily s u.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily s u.toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b < 2 * (q + 1)) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply Erdos1011.Packing.Uniform.supportSurplus_le_of_values
    hA hB hcompat
  intro R J hJ hJR
  obtain ⟨a, b, hab⟩ := erdos1011_exists_value_of_rows hnodup hu hw
    (bound := fun _ => 2 * q + 1)
    (fun r j hr hj hjr => by
      obtain ⟨a, b, h⟩ := hcert r j hr hj hjr
      exact ⟨a, b, by omega⟩) hJ hJR
  exact ⟨a, b, by omega⟩

/-- slack 일반형의 마스크 버전. 행 상한은 타이트 합집합
마스크 r의 decode에 대한 t 값으로 주어진다. -/
theorem erdos1011_supportSurplus_le_of_mask_rows_slack {s q : Nat}
    {u : List Nat} {A B : Finset (Finset (Fin s))}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hA : A ⊆ erdos1011DecodeFamily s u.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily s u.toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (t : Finset (Fin s) → Nat)
    (hslack : ∀ P, P ⊆ A →
      (∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J) →
      (∀ I ∈ P, ∃ J ∈ B,
        Erdos1011.supportHits P J = J.card ∧ ¬Disjoint I J) →
      t (Erdos1011.supportTightUnion P B) ≤ Erdos1011.Packing.slack P B)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b ≤
        2 * (q + t (erdos1011Decode s r)) + 1) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply erdos1011_supportSurplus_le_of_values_slack hA hB hcompat t hslack
  intro R J hJ hJR
  exact erdos1011_exists_value_of_rows hnodup hu hw
    (bound := fun R => 2 * (q + t R) + 1) hcert hJ hJR

/-- coverage+slack+parity 형태의 마스크 버전: B가 전체를 덮고
full 행(r = 2^s-1) 값 ≤ 2q+1, 비-full 행 값 ≤ 2q+3이면
surplus ≤ q. -/
theorem erdos1011_supportSurplus_le_of_mask_rows_coverage {s q : Nat}
    {u : List Nat} {A B : Finset (Finset (Fin s))}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hA : A ⊆ erdos1011DecodeFamily s u.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily s u.toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b ≤
        if r = 2 ^ s - 1 then 2 * q + 1 else 2 * q + 3) :
    Erdos1011.supportSurplus A B ≤ q := by
  apply erdos1011_supportSurplus_le_of_values_coverage hA hB hcompat hcov
  intro R J hJ hJR
  apply erdos1011_exists_value_of_rows hnodup hu hw
    (bound := fun R => if R = Finset.univ then 2 * q + 1 else 2 * q + 3)
    _ hJ hJR
  intro r j hr hj hjr
  obtain ⟨a, b, h⟩ := hcert r j hr hj hjr
  refine ⟨a, b, ?_⟩
  have hiff := erdos1011_decode_eq_univ_iff hr
  by_cases hfull : r = 2 ^ s - 1
  · simp only [hiff.mpr hfull, ite_true]
    simpa [hfull] using h
  · have hnot : erdos1011Decode s r ≠ Finset.univ :=
      fun hde => hfull (hiff.mp hde)
    simp only [hnot, ite_false]
    simpa [hfull] using h

/- 마스크 족 A B : Finset Nat 버전. 결론은 우리
erdos1011Surplus (Int) ≤ q이다. -/

theorem erdos1011_supportHits_decodeFamily {s : Nat} {F : Finset Nat}
    (hF : ∀ i ∈ F, i < 2 ^ s) {j : Nat} (hj : j < 2 ^ s) :
    Erdos1011.supportHits (erdos1011DecodeFamily s F)
        (erdos1011Decode s j) =
      erdos1011CrossCount F j := by
  unfold Erdos1011.supportHits erdos1011CrossCount erdos1011DecodeFamily
  rw [Finset.sum_image, Finset.card_filter]
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i &&& j = 0
    · have hd : Disjoint (erdos1011Decode s i) (erdos1011Decode s j) :=
        (erdos1011_and_eq_zero_iff_disjoint (hF i hi) hj).mp h
      simp only [Nat.and_comm j i]
      simp [hd, h]
    · have hd : ¬Disjoint (erdos1011Decode s i) (erdos1011Decode s j) :=
        fun hd => h ((erdos1011_and_eq_zero_iff_disjoint (hF i hi) hj).mpr hd)
      simp only [Nat.and_comm j i]
      simp [hd, h]
  · intro x hx y hy hxy
    exact erdos1011_decode_inj (hF x hx) (hF y hy) hxy

theorem erdos1011_supportWeight_decodeFamily {s : Nat} {F : Finset Nat}
    (hF : ∀ i ∈ F, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card) :
    Erdos1011.supportWeight (erdos1011DecodeFamily s F) =
      ∑ i ∈ F, erdos1011Weight16 i := by
  unfold Erdos1011.supportWeight erdos1011DecodeFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    exact (hw i (hF i hi)).symm
  · intro x hx y hy hxy
    exact erdos1011_decode_inj (hF x hx) (hF y hy) hxy

theorem erdos1011_degreeCompatible_decodeFamily {s : Nat}
    {A B : Finset Nat}
    (hA : ∀ i ∈ A, i < 2 ^ s) (hB : ∀ i ∈ B, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hDC : Erdos1011DegreeCompatible A B) :
    Erdos1011.DegreeCompatible
      (erdos1011DecodeFamily s A) (erdos1011DecodeFamily s B) := by
  unfold Erdos1011.DegreeCompatible
  constructor
  · intro I hI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    rw [erdos1011_supportHits_decodeFamily hB (hA i hi), ← hw i (hA i hi)]
    exact hDC.1 i hi
  · intro J hJ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hJ
    rw [erdos1011_supportHits_decodeFamily hA (hB j hj), ← hw j (hB j hj)]
    exact hDC.2 j hj

/-- 우리 Int surplus는 vendored Nat supportSurplus 이하이다
(후자는 자연수 뺄셈이라 음수 surplus를 0으로 자른다). -/
theorem erdos1011_surplus_le_supportSurplus_decodeFamily {s : Nat}
    {A B : Finset Nat}
    (hA : ∀ i ∈ A, i < 2 ^ s) (hB : ∀ i ∈ B, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card) :
    erdos1011Surplus A B ≤
      (Erdos1011.supportSurplus
        (erdos1011DecodeFamily s A) (erdos1011DecodeFamily s B) : Int) := by
  have hcross :
      Erdos1011.supportCross
          (erdos1011DecodeFamily s A) (erdos1011DecodeFamily s B) =
        ∑ i ∈ A, erdos1011CrossCount B i := by
    unfold Erdos1011.supportCross erdos1011DecodeFamily
    rw [Finset.sum_image]
    · have hdc := erdos1011_cross_double_count A B
      have hnat : (∑ j ∈ B, erdos1011CrossCount A j) =
          ∑ i ∈ A, erdos1011CrossCount B i := by
        exact_mod_cast hdc
      rw [← hnat]
      apply Finset.sum_congr rfl
      intro j hj
      exact erdos1011_supportHits_decodeFamily hA (hB j hj)
    · intro x hx y hy hxy
      exact erdos1011_decode_inj (hB x hx) (hB y hy) hxy
  have h1 : erdos1011Surplus A B =
      ((∑ i ∈ A, erdos1011Weight16 i : Nat) : Int) +
        ((∑ j ∈ B, erdos1011Weight16 j : Nat) : Int) -
        ((∑ i ∈ A, erdos1011CrossCount B i : Nat) : Int) := by
    unfold erdos1011Surplus
    push_cast
    ring
  rw [h1]
  unfold Erdos1011.supportSurplus
  rw [erdos1011_supportWeight_decodeFamily hA hw,
    erdos1011_supportWeight_decodeFamily hB hw, hcross]
  omega

theorem erdos1011_decodeFamily_subset_of_mem {s : Nat}
    {u : List Nat} {F : Finset Nat} (hF : ∀ i ∈ F, i ∈ u) :
    erdos1011DecodeFamily s F ⊆
      erdos1011DecodeFamily s u.toFinset := by
  intro I hI
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
  exact Finset.mem_image.mpr
    ⟨i, List.mem_toFinset.mpr (hF i hi), rfl⟩

/-- plain 형태, 마스크 족 버전: A B ⊆ u, DegreeCompatible,
행 값 < 2(q+1)이면 erdos1011Surplus A B ≤ q. -/
theorem erdos1011_surplus_le_of_mask_rows {s q : Nat}
    {u : List Nat} {A B : Finset Nat}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hAu : ∀ i ∈ A, i ∈ u) (hBu : ∀ i ∈ B, i ∈ u)
    (hDC : Erdos1011DegreeCompatible A B)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b < 2 * (q + 1)) :
    erdos1011Surplus A B ≤ q := by
  have hAbound : ∀ i ∈ A, i < 2 ^ s := fun i hi => hu i (hAu i hi)
  have hBbound : ∀ i ∈ B, i < 2 ^ s := fun i hi => hu i (hBu i hi)
  have hle := erdos1011_supportSurplus_le_of_mask_rows hnodup hu hw
    (erdos1011_decodeFamily_subset_of_mem hAu)
    (erdos1011_decodeFamily_subset_of_mem hBu)
    (erdos1011_degreeCompatible_decodeFamily hAbound hBbound hw hDC)
    hcert
  have hsurp := erdos1011_surplus_le_supportSurplus_decodeFamily
    hAbound hBbound hw
  omega

/-- coverage+slack+parity 형태, 마스크 족 버전: B가 전체를
덮고 full 행 값 ≤ 2q+1, 비-full 행 값 ≤ 2q+3이면
erdos1011Surplus A B ≤ q. -/
theorem erdos1011_surplus_le_of_mask_rows_coverage {s q : Nat}
    {u : List Nat} {A B : Finset Nat}
    (hnodup : u.Nodup) (hu : ∀ i ∈ u, i < 2 ^ s)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hAu : ∀ i ∈ A, i ∈ u) (hBu : ∀ i ∈ B, i ∈ u)
    (hDC : Erdos1011DegreeCompatible A B)
    (hcov : Erdos1011Coverage s B)
    (hcert : ∀ r j, r < 2 ^ s → j ∈ u → j &&& r = j →
      ∃ a b, erdos1011Row u r j a b ≤
        if r = 2 ^ s - 1 then 2 * q + 1 else 2 * q + 3) :
    erdos1011Surplus A B ≤ q := by
  have hAbound : ∀ i ∈ A, i < 2 ^ s := fun i hi => hu i (hAu i hi)
  have hBbound : ∀ i ∈ B, i < 2 ^ s := fun i hi => hu i (hBu i hi)
  have hcov' : ∀ v : Fin s,
      ∃ J ∈ erdos1011DecodeFamily s B, v ∈ J := by
    intro v
    obtain ⟨i, hiB, hbit⟩ := hcov v.val v.isLt
    exact ⟨erdos1011Decode s i,
      Finset.mem_image.mpr ⟨i, hiB, rfl⟩,
      by simp [erdos1011_mem_decode, hbit]⟩
  have hle := erdos1011_supportSurplus_le_of_mask_rows_coverage
    hnodup hu hw
    (erdos1011_decodeFamily_subset_of_mem hAu)
    (erdos1011_decodeFamily_subset_of_mem hBu)
    (erdos1011_degreeCompatible_decodeFamily hAbound hBbound hw hDC)
    hcov' hcert
  have hsurp := erdos1011_surplus_le_supportSurplus_decodeFamily
    hAbound hBbound hw
  omega

/- hw discharge: s=8,9,10에서 weight16은 실제 비트 수이다.
vendored Mask.weight와 비교해 decide +kernel로 검사한다. -/

set_option maxRecDepth 65536 in
theorem erdos1011_weight16_eq_card_decode_8 :
    ∀ m, m < 2 ^ 8 →
      erdos1011Weight16 m = (erdos1011Decode 8 m).card := by
  have h : ∀ m : Erdos1011.Packing.Mask.Code 8,
      erdos1011Weight16 m.val = Erdos1011.Packing.Mask.weight 8 m := by
    decide +kernel
  intro m hm
  rw [h ⟨m, hm⟩, Erdos1011.Packing.Mask.weight_eq_card_decode]
  congr 1

set_option maxRecDepth 65536 in
theorem erdos1011_weight16_eq_card_decode_9 :
    ∀ m, m < 2 ^ 9 →
      erdos1011Weight16 m = (erdos1011Decode 9 m).card := by
  have h : ∀ m : Erdos1011.Packing.Mask.Code 9,
      erdos1011Weight16 m.val = Erdos1011.Packing.Mask.weight 9 m := by
    decide +kernel
  intro m hm
  rw [h ⟨m, hm⟩, Erdos1011.Packing.Mask.weight_eq_card_decode]
  congr 1

set_option maxRecDepth 65536 in
theorem erdos1011_weight16_eq_card_decode_10 :
    ∀ m, m < 2 ^ 10 →
      erdos1011Weight16 m = (erdos1011Decode 10 m).card := by
  have h : ∀ m : Erdos1011.Packing.Mask.Code 10,
      erdos1011Weight16 m.val = Erdos1011.Packing.Mask.weight 10 m := by
    decide +kernel
  intro m hm
  rw [h ⟨m, hm⟩, Erdos1011.Packing.Mask.weight_eq_card_decode]
  congr 1
