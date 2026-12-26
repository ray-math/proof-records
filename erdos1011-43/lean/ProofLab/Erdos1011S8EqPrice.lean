import ProofLab.Erdos1011PriceBridge
import ProofLab.Erdos1011S8EqSemantic

/- Erdős #1011, s=8 등호 구조 접합에 필요한 P/R/J 패키지
(2026-12-21 착수, 빌드 검증 전).

기존 erdos1011_supportSurplus_le_of_values_slack
(Erdos1011PriceBridge)는 최소 대표원 P, tight 합집합 R,
최대 크기 tight 원소 J, singleton capacity(hcap), 가격
부등식(weight_le_of_price)을 증명 내부에서만 쓰고 결론
surplus≤q만 내보낸다. 등호 구조 시스템의 bJ/singcap/priceW/
Wcap 행은 바로 그 내부 대상들이 필요하므로, 같은 구성을
패키지로 꺼낸다.

기존 파일의 명제는 바꾸지 않기 위해 PriceBridge는 건드리지
않고, private인 constraints/hit/price 정의를 이 파일에
erdos1011S8Eq* 이름으로 복제했다. 빌드 검증 후 PriceBridge
쪽 private을 풀어 중복을 없애는 것이 후속 정리이다.

패키지 결론 (A B U : Finset (Finset (Fin s)), B 비어 있지 않음):
* P⊆A, P가 B 지배, P 극소성 (각 원소가 tight B 원소와 교차)
* R=tight 합집합, J∈B tight, J⊆R, J는 tight 중 최대 크기
* R의 각 정점은 tight B 원소에 들어간다 (BcovR 행 근거)
* R에 들어가지 않는 B 원소는 non-tight (exc q=b 행 근거)
* singleton capacity: v∈R\J이면 v를 담은 P 원소 ≤|J|
  (singcap 행 근거)
* 가격 부등식: P⊆U'⊆U인 모든 U'와 가격 a b에서
  2·weight(P)≤value(U',R,J,a,b) (priceW/Wcap 행 근거.
  U'를 실제 독립 마스크 족으로 잡으면 killed 항 형태가 된다)
* surplus≤weight(P)-slack(P,B) (surplus 행 근거, Nat 뺄셈)

마스크 언어(A B P : Finset Nat, crossCount/weight16)로의
번역과 대표형 수송은 후속이다. -/

/-- 가격 제약 집합: none은 J 교차 제약, some v는 v∈R\J singleton. -/
private def erdos1011S8EqConstraints {s : Nat}
    (R J : Finset (Fin s)) : Finset (Option (Fin s)) :=
  insert none ((R \ J).map Function.Embedding.some)

private def erdos1011S8EqHit {s : Nat} (J I : Finset (Fin s)) :
    Option (Fin s) → Bool
  | none => decide (¬Disjoint I J)
  | some e => decide (e ∈ I)

private def erdos1011S8EqPrice {s : Nat} (a b : Nat) :
    Option (Fin s) → Nat
  | none => b
  | some _ => a

private theorem erdos1011_s8eq_charge_eq {s : Nat}
    (R J I : Finset (Fin s)) (a b : Nat) :
    Erdos1011.Packing.charge (erdos1011S8EqConstraints R J)
        (erdos1011S8EqHit J) (erdos1011S8EqPrice a b) I =
      a * (I ∩ (R \ J)).card + if Disjoint I J then 0 else b := by
  unfold Erdos1011.Packing.charge erdos1011S8EqConstraints
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  simp [erdos1011S8EqHit, erdos1011S8EqPrice, Nat.mul_comm,
    Finset.inter_comm, Nat.add_comm]

/-- 최소 대표원 P, tight 합집합 R, 최대 크기 tight 원소 J의
패키지와 그 성질들. -/
theorem erdos1011_exists_tight_package {s : Nat}
    {A B U : Finset (Finset (Fin s))}
    (hA : A ⊆ U) (hB : B ⊆ U)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hBne : B.Nonempty) :
    ∃ P R J,
      P ⊆ A ∧
      (∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K) ∧
      (∀ I ∈ P, ∃ K ∈ B,
        Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K) ∧
      R = Erdos1011.supportTightUnion P B ∧
      J ∈ B ∧
      Erdos1011.supportHits P J = J.card ∧
      J ⊆ R ∧
      (∀ K ∈ B, Erdos1011.supportHits P K = K.card →
        K.card ≤ J.card) ∧
      (∀ v ∈ R, ∃ K ∈ B,
        Erdos1011.supportHits P K = K.card ∧ v ∈ K) ∧
      (∀ K ∈ B, ¬K ⊆ R →
        K.card < Erdos1011.supportHits P K) ∧
      (∀ v ∈ R, v ∉ J →
        Erdos1011.Packing.hitCount P
          (fun I j => decide (j ∈ I)) v ≤ J.card) ∧
      (∀ U' : Finset (Finset (Fin s)), P ⊆ U' → U' ⊆ U →
        ∀ a b : Nat,
          2 * Erdos1011.supportWeight P ≤
            Erdos1011.Packing.Uniform.value U' R J a b) ∧
      Erdos1011.supportSurplus A B ≤
        Erdos1011.supportWeight P - Erdos1011.Packing.slack P B := by
  obtain ⟨P, hP, hdom, hmin⟩ :=
    Erdos1011.exists_support_minimal_representative hcompat.2
  set R := Erdos1011.supportTightUnion P B with hRdef
  set T := Erdos1011.supportTightMembers P B with hTdef
  have hTne : T.Nonempty := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨K, hKB⟩ := hBne
      refine ⟨K, Finset.mem_filter.mpr ⟨hKB, ?_⟩⟩
      have hzero : K.card = 0 := Nat.eq_zero_of_le_zero (by
        simpa [Erdos1011.supportHits] using hdom K hKB)
      change Erdos1011.supportHits ∅ K = K.card
      simp [Erdos1011.supportHits, hzero]
    · obtain ⟨I, hI⟩ := hne
      obtain ⟨K, hKB, hK, -⟩ := hmin I hI
      exact ⟨K, Finset.mem_filter.mpr ⟨hKB, hK⟩⟩
  obtain ⟨J, hJ, hmax⟩ := T.exists_max_image Finset.card hTne
  obtain ⟨hJB, ht⟩ := Finset.mem_filter.mp hJ
  have hJR : J ⊆ R :=
    fun v hv => Erdos1011.mem_supportTightUnion_iff.mpr
      ⟨J, hJB, ht, hv⟩
  have hmax' : ∀ K ∈ B,
      Erdos1011.supportHits P K = K.card → K.card ≤ J.card :=
    fun K hKB hK => hmax K (Finset.mem_filter.mpr ⟨hKB, hK⟩)
  have hcovR : ∀ v ∈ R, ∃ K ∈ B,
      Erdos1011.supportHits P K = K.card ∧ v ∈ K :=
    fun v hv => Erdos1011.mem_supportTightUnion_iff.mp hv
  have hnonTight : ∀ K ∈ B, ¬K ⊆ R →
      K.card < Erdos1011.supportHits P K := by
    intro K hKB hKR
    have hdomK := hdom K hKB
    rcases Nat.lt_or_eq_of_le hdomK with hlt | heq
    · exact hlt
    · exfalso
      exact hKR (fun v hv =>
        Erdos1011.mem_supportTightUnion_iff.mpr
          ⟨K, hKB, heq.symm, hv⟩)
  have hsingcap : ∀ v ∈ R, v ∉ J →
      Erdos1011.Packing.hitCount P
        (fun I j => decide (j ∈ I)) v ≤ J.card := by
    intro v hvR _
    obtain ⟨L, hLB, hL, hvL⟩ := hcovR v hvR
    exact Erdos1011.Packing.singleton_capacity (P := P) (B := B)
      ⟨L, Finset.mem_filter.mpr ⟨hLB, hL⟩, hvL⟩
      (fun M hM _ => hmax M hM)
  have hprice : ∀ U' : Finset (Finset (Fin s)), P ⊆ U' →
      U' ⊆ U → ∀ a b : Nat,
        2 * Erdos1011.supportWeight P ≤
          Erdos1011.Packing.Uniform.value U' R J a b := by
    intro U' hPU' _ a b
    have hcap : ∀ x ∈ erdos1011S8EqConstraints R J,
        Erdos1011.Packing.hitCount P (erdos1011S8EqHit J) x ≤
          J.card := by
      intro x hx
      unfold erdos1011S8EqConstraints at hx
      rcases Finset.mem_insert.mp hx with rfl | hsing
      · have h1 : Erdos1011.Packing.hitCount P
            (erdos1011S8EqHit J) none =
            Erdos1011.supportHits P J := by
          unfold Erdos1011.Packing.hitCount
            Erdos1011.supportHits
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro I _
          by_cases hdis : Disjoint I J <;>
            simp [erdos1011S8EqHit, hdis]
        rw [h1, ht]
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hsing
        have hvR : v ∈ R := (Finset.mem_sdiff.mp hv).1
        have hvJ : v ∉ J := (Finset.mem_sdiff.mp hv).2
        have h1 : Erdos1011.Packing.hitCount P
            (erdos1011S8EqHit J) (some v) =
            Erdos1011.Packing.hitCount P
              (fun I j => decide (j ∈ I)) v := rfl
        change Erdos1011.Packing.hitCount P (erdos1011S8EqHit J) (some v) ≤ J.card
        rw [h1]
        exact hsingcap v hvR hvJ
    have hsub : P ⊆ U'.filter (fun I => ¬Disjoint I R) := by
      intro I hI
      obtain ⟨K, hKB, hK, hmeet⟩ := hmin I hI
      obtain ⟨v, hvI, hvK⟩ := Finset.not_disjoint_iff.mp hmeet
      refine Finset.mem_filter.mpr ⟨hPU' hI, ?_⟩
      exact Finset.not_disjoint_iff.mpr
        ⟨v, hvI, Erdos1011.mem_supportTightUnion_iff.mpr
          ⟨K, hKB, hK, hvK⟩⟩
    have hbound := Erdos1011.Packing.price_bound Finset.card
      (erdos1011S8EqHit J) (fun _ => J.card)
      (erdos1011S8EqPrice a b) 2 hsub hcap
    have hcost : (∑ x ∈ erdos1011S8EqConstraints R J,
          J.card * erdos1011S8EqPrice a b x) =
        J.card * (b + a * (R \ J).card) := by
      simp [erdos1011S8EqConstraints, erdos1011S8EqPrice]
      ring
    have hexcess : (∑ I ∈ U'.filter (fun I => ¬Disjoint I R),
          (2 * I.card -
            Erdos1011.Packing.charge (erdos1011S8EqConstraints R J)
              (erdos1011S8EqHit J) (erdos1011S8EqPrice a b) I)) ≤
        ∑ I ∈ U',
          Erdos1011.Packing.Uniform.excess R J I a b := by
      calc (∑ I ∈ U'.filter (fun I => ¬Disjoint I R),
              (2 * I.card -
                Erdos1011.Packing.charge
                  (erdos1011S8EqConstraints R J)
                  (erdos1011S8EqHit J)
                  (erdos1011S8EqPrice a b) I))
          = ∑ I ∈ U'.filter (fun I => ¬Disjoint I R),
              Erdos1011.Packing.Uniform.excess R J I a b := by
            apply Finset.sum_congr rfl
            intro I hI
            have hIR : ¬Disjoint I R :=
              (Finset.mem_filter.mp hI).2
            unfold Erdos1011.Packing.Uniform.excess
            rw [if_neg hIR, erdos1011_s8eq_charge_eq]
        _ ≤ ∑ I ∈ U',
              Erdos1011.Packing.Uniform.excess R J I a b :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
              (fun I _ _ => Nat.zero_le _)
    unfold Erdos1011.Packing.Uniform.value
      Erdos1011.supportWeight
    omega
  refine ⟨P, R, J, hP, hdom, hmin, rfl, hJB, ht, hJR, hmax',
    hcovR, hnonTight, hsingcap, hprice, ?_⟩
  exact Erdos1011.Packing.supportSurplus_le_weight_sub_slack
    hcompat hP hdom

#print axioms erdos1011_exists_tight_package

/- ## 마스크 언어 번역 -/

theorem erdos1011_decodeFamily_encode_image (s : Nat)
    (F : Finset (Finset (Fin s))) :
    erdos1011DecodeFamily s (F.image (erdos1011Encode s)) = F := by
  ext I
  constructor
  · intro hI
    obtain ⟨m, hm, hdecode⟩ := Finset.mem_image.mp hI
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hm
    rw [erdos1011_decode_encode] at hdecode
    rw [← hdecode]
    exact hJ
  · intro hI
    exact Finset.mem_image.mpr
      ⟨erdos1011Encode s I,
        Finset.mem_image.mpr ⟨I, hI, rfl⟩,
        erdos1011_decode_encode I⟩

theorem erdos1011_encode_injective (s : Nat) :
    Function.Injective (erdos1011Encode s) := by
  intro I J h
  have h2 := congrArg (erdos1011Decode s) h
  rwa [erdos1011_decode_encode, erdos1011_decode_encode] at h2

theorem erdos1011_weight_encode_image
    (F : Finset (Finset (Fin 8))) :
    erdos1011Weight (F.image (erdos1011Encode 8)) =
      (Erdos1011.supportWeight F : Int) := by
  unfold erdos1011Weight Erdos1011.supportWeight
  rw [Finset.sum_image
    (fun I _ J _ h => erdos1011_encode_injective 8 h)]
  push_cast
  apply Finset.sum_congr rfl
  intro I _
  have h := erdos1011_weight16_eq_card_decode_8
    (erdos1011Encode 8 I) (erdos1011_encode_lt 8 I)
  rw [erdos1011_decode_encode] at h
  change (erdos1011Weight16 (erdos1011Encode 8 I) : Int) = (I.card : Int)
  exact_mod_cast h

theorem erdos1011_image_encode_subset_of_subset_decodeFamily
    {F : Finset (Finset (Fin 8))} {A : Finset Nat}
    (hA : ∀ i ∈ A, i < 256)
    (hsub : F ⊆ erdos1011DecodeFamily 8 A) :
    F.image (erdos1011Encode 8) ⊆ A := by
  intro m hm
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨i, hiA, hiI⟩ := Finset.mem_image.mp (hsub hI)
  rw [← hiI, erdos1011_encode_decode (hA i hiA)]
  exact hiA

/-- 마스크 버전 패키지: 의미론 접합
(erdos1011_s8eqValuation_satisfies_rows)의 등호 구조 조건 중
P/R/J에서 오는 것들을 그대로 내보낸다. R은 tight 합집합
마스크, J는 최대 크기 tight 원소 마스크이다.
대표형 수송((R,J)를 5타입 중 하나로 보내는 순열)은 아직
없으므로, 이 패키지의 (R,J)가 대표 타입과 다르면 잎 인증서를
바로 적용할 수 없다. -/
theorem erdos1011_exists_tight_package_mask {ell alpha : Nat}
    {E : Nat → Nat → Bool} {A B : Finset Nat}
    (hAU : ∀ I ∈ A, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hAind : ∀ I ∈ A, erdos1011LPKilled 8 ell E I = 0)
    (hDC : Erdos1011DegreeCompatible A B)
    (hBne : B.Nonempty) :
    ∃ P R J,
      P ⊆ A ∧
      (∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha) ∧
      J ∈ B ∧ R < 256 ∧ J < 256 ∧
      (∀ K ∈ B,
        erdos1011Weight16 K ≤ erdos1011CrossCount P K) ∧
      (∀ I ∈ P, ∃ K ∈ B,
        K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧ I &&& K ≠ 0) ∧
      (∀ v : Nat, v < 8 → R.testBit v = true →
        ∃ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧
          K.testBit v = true) ∧
      (∀ K ∈ B, K &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0 →
        erdos1011Weight16 K < erdos1011CrossCount P K) ∧
      (∀ v : Nat, v < 8 → R.testBit v = true →
        ¬ J.testBit v = true →
        ((P.filter (fun I => I.testBit v = true)).card : Int) ≤
          erdos1011Weight16 J) ∧
      (∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
        2 * erdos1011Weight P ≤
          (erdos1011Row (erdos1011CapUniverse 8 ell alpha)
            R J a b : Int) -
          ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
            (erdos1011Residue R J a b I : Int) *
              erdos1011LPKilled 8 ell E I)).sum) ∧
      erdos1011Surplus A B ≤
        erdos1011Weight P - erdos1011Slack P B := by
  have hA256 : ∀ I ∈ A, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse (hAU I hI)).1
    omega
  have hB256 : ∀ I ∈ B, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse (hBU I hI)).1
    omega
  obtain ⟨P', R', J', hP', hdom', hmin', hR'eq, hJ'B, ht', hJ'R,
    -, hcovR', hnonTight', hsingcap', hprice', -⟩ :=
    erdos1011_exists_tight_package
      (erdos1011_decodeFamily_subset_of_mem hAU)
      (erdos1011_decodeFamily_subset_of_mem hBU)
      (erdos1011_degreeCompatible_decodeFamily hA256 hB256
        erdos1011_weight16_eq_card_decode_8 hDC)
      (by obtain ⟨K, hKB⟩ := hBne
          exact ⟨erdos1011Decode 8 K,
            Finset.mem_image.mpr ⟨K, hKB, rfl⟩⟩)
  set P := P'.image (erdos1011Encode 8) with hPdef
  set R := erdos1011Encode 8 R' with hRdef
  set J := erdos1011Encode 8 J' with hJdef
  have hPA : P ⊆ A :=
    erdos1011_image_encode_subset_of_subset_decodeFamily hA256 hP'
  have hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha :=
    fun I hI => hAU I (hPA hI)
  have hP256 : ∀ I ∈ P, I < 256 :=
    fun I hI => hA256 I (hPA hI)
  have hJB : J ∈ B := by
    obtain ⟨K, hKB, hKJ⟩ := Finset.mem_image.mp hJ'B
    have : J = K := by
      rw [hJdef, ← hKJ, erdos1011_encode_decode (hB256 K hKB)]
    rw [this]
    exact hKB
  have hdecodeP : erdos1011DecodeFamily 8 P = P' :=
    erdos1011_decodeFamily_encode_image 8 P'
  have hdecodeR : erdos1011Decode 8 R = R' :=
    erdos1011_decode_encode R'
  have hdecodeJ : erdos1011Decode 8 J = J' :=
    erdos1011_decode_encode J'
  have hcross : ∀ K : Nat, K < 256 →
      erdos1011CrossCount P K =
        Erdos1011.supportHits P' (erdos1011Decode 8 K) := by
    intro K hK
    rw [← erdos1011_supportHits_decodeFamily (s := 8) hP256 hK, hdecodeP]
  have hweightK : ∀ K : Nat, K < 256 →
      erdos1011Weight16 K = (erdos1011Decode 8 K).card :=
    fun K hK => erdos1011_weight16_eq_card_decode_8 K hK
  have hsubR : ∀ K : Nat, K < 256 →
      (K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ↔
        erdos1011Decode 8 K ⊆ R') := by
    intro K hK
    have hR256 : R < 256 := erdos1011_encode_lt 8 R'
    have h1 : K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ↔
        K &&& R = K := by
      constructor
      · intro h
        apply Nat.eq_of_testBit_eq
        intro v
        rw [Nat.testBit_and]
        by_cases hv : K.testBit v
        · have hbit : (K &&& ((2 ^ 8 - 1) ^^^ R)).testBit v =
              false := by rw [h]; simp
          rw [Nat.testBit_and, hv] at hbit
          simp only [Bool.true_and] at hbit
          by_cases hv8 : v < 8
          · have h255 : (2 ^ 8 - 1 : Nat).testBit v = true := by
              rw [Nat.testBit_two_pow_sub_one]
              simp [hv8]
            rw [Nat.testBit_xor, h255] at hbit
            cases hRv : R.testBit v with
            | true => simp [hv]
            | false => simp [hRv] at hbit
          · have hKlt : K < 2 ^ v :=
              (show K < 2 ^ 8 from hK).trans_le (Nat.pow_le_pow_right
                Nat.zero_lt_two (show 8 ≤ v by omega))
            rw [Nat.testBit_lt_two_pow hKlt] at hv
            exact absurd hv (by simp)
        · cases hKv : K.testBit v with
          | false => simp [hKv]
          | true => exact absurd hKv hv
      · intro h
        apply Nat.eq_of_testBit_eq
        intro v
        rw [Nat.testBit_and]
        by_cases hv : K.testBit v
        · have hbit : (K &&& R).testBit v = true := by
            rw [h]; exact hv
          rw [Nat.testBit_and, hv] at hbit
          simp only [Bool.true_and] at hbit
          rw [Nat.testBit_xor, hbit]
          by_cases hv8 : v < 8
          · have h255 : (2 ^ 8 - 1 : Nat).testBit v = true := by
              rw [Nat.testBit_two_pow_sub_one]
              simp [hv8]
            simp [hv]
            exact h255
          · have hRlt : R < 2 ^ v :=
              (show R < 2 ^ 8 from hR256).trans_le (Nat.pow_le_pow_right
                Nat.zero_lt_two (show 8 ≤ v by omega))
            rw [Nat.testBit_lt_two_pow hRlt] at hbit
            exact absurd hbit (by simp)
        · cases hKv : K.testBit v with
          | false => simp [hKv]
          | true => exact absurd hKv hv
    rw [h1, ← erdos1011_decode_subset_iff (s := 8) hK hR256, hdecodeR]
  refine ⟨P, R, J, hPA, hPU, hJB, erdos1011_encode_lt 8 R',
    erdos1011_encode_lt 8 J', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hKB
    rw [hweightK K (hB256 K hKB), hcross K (hB256 K hKB)]
    exact hdom' _ (Finset.mem_image.mpr ⟨K, hKB, rfl⟩)
  · intro I hIP
    obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hIP
    obtain ⟨K', hK'B, hK'tight, hmeet⟩ := hmin' I' hI'
    obtain ⟨K, hKB, hKK'⟩ := Finset.mem_image.mp hK'B
    refine ⟨K, hKB, ?_, ?_⟩
    · rw [hsubR K (hB256 K hKB), hKK']
      intro v hv
      rw [hR'eq]
      exact Erdos1011.mem_supportTightUnion_iff.mpr
        ⟨K', hK'B, hK'tight, hv⟩
    · intro hzero
      apply hmeet
      have hdis := (erdos1011_and_eq_zero_iff_disjoint
        (erdos1011_encode_lt 8 I') (hB256 K hKB)).mp hzero
      rwa [erdos1011_decode_encode, hKK'] at hdis
  · intro v hv8 hRv
    have hvR' : (⟨v, hv8⟩ : Fin 8) ∈ R' := by
      have h1 : (⟨v, hv8⟩ : Fin 8) ∈ erdos1011Decode 8 R := by
        rw [erdos1011_mem_decode]
        exact hRv
      rwa [hdecodeR] at h1
    obtain ⟨K', hK'B, hK'tight, hvK'⟩ := hcovR' _ hvR'
    obtain ⟨K, hKB, hKK'⟩ := Finset.mem_image.mp hK'B
    refine ⟨K, hKB, ?_, ?_⟩
    · rw [hsubR K (hB256 K hKB), hKK']
      intro w hw
      rw [hR'eq]
      exact Erdos1011.mem_supportTightUnion_iff.mpr
        ⟨K', hK'B, hK'tight, hw⟩
    · have h1 : (⟨v, hv8⟩ : Fin 8) ∈ erdos1011Decode 8 K := by
        rw [hKK']
        exact hvK'
      rwa [erdos1011_mem_decode] at h1
  · intro K hKB hmask
    have hnotsub : ¬ erdos1011Decode 8 K ⊆ R' := by
      intro hsub
      exact hmask ((hsubR K (hB256 K hKB)).mpr hsub)
    have h := hnonTight' _ (Finset.mem_image.mpr ⟨K, hKB, rfl⟩)
      hnotsub
    rw [hweightK K (hB256 K hKB), hcross K (hB256 K hKB)]
    exact h
  · intro v hv8 hRv hJv
    have hvR' : (⟨v, hv8⟩ : Fin 8) ∈ R' := by
      have h1 : (⟨v, hv8⟩ : Fin 8) ∈ erdos1011Decode 8 R := by
        rw [erdos1011_mem_decode]
        exact hRv
      rwa [hdecodeR] at h1
    have hvJ' : (⟨v, hv8⟩ : Fin 8) ∉ J' := by
      intro hvJ
      apply hJv
      have h1 := erdos1011_testBit_encode J' (⟨v, hv8⟩ : Fin 8)
      rw [← hJdef] at h1
      simp [hvJ] at h1
      exact h1
    have h := hsingcap' _ hvR' hvJ'
    have hcard : ((P.filter
          (fun I => I.testBit v = true)).card : Int) =
        (Erdos1011.Packing.hitCount P'
          (fun I j => decide (j ∈ I)) (⟨v, hv8⟩ : Fin 8) : Int) := by
      unfold Erdos1011.Packing.hitCount
      have hfiltereq : P.filter (fun I => I.testBit v = true) =
          (P'.filter (fun I =>
            decide ((⟨v, hv8⟩ : Fin 8) ∈ I))).image
            (erdos1011Encode 8) := by
        ext m
        constructor
        · intro hm
          obtain ⟨hmP, hmv⟩ := Finset.mem_filter.mp hm
          obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hmP
          refine Finset.mem_image.mpr ⟨I', ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨hI', ?_⟩
          have h1 := erdos1011_testBit_encode I'
            (⟨v, hv8⟩ : Fin 8)
          rw [hmv] at h1
          exact h1.symm
        · intro hm
          obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨hI'P, hvI'⟩ := Finset.mem_filter.mp hI'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨I', hI'P, rfl⟩, ?_⟩
          have h1 := erdos1011_testBit_encode I'
            (⟨v, hv8⟩ : Fin 8)
          simp at hvI'
          rw [h1]
          simp [hvI']
      rw [hfiltereq, Finset.card_image_of_injOn
        (fun I _ J' _ h => erdos1011_encode_injective 8 h)]
    rw [hcard]
    have hweightJ : erdos1011Weight16 J = J'.card := by
      rw [hweightK J (erdos1011_encode_lt 8 J'), hdecodeJ]
    omega
  · intro a ha b hb
    -- 실제 독립 마스크만 남긴 universe로 가격 부등식 적용
    set Uactual := (erdos1011CapUniverse 8 ell alpha).filter
      (fun I => erdos1011LPKilled 8 ell E I = 0) with hUactual
    have hP'U' : P' ⊆ erdos1011DecodeFamily 8 Uactual.toFinset := by
      intro I' hI'
      have hencP : erdos1011Encode 8 I' ∈ P :=
        Finset.mem_image.mpr ⟨I', hI', rfl⟩
      have hencA : erdos1011Encode 8 I' ∈ A := hPA hencP
      refine Finset.mem_image.mpr
        ⟨erdos1011Encode 8 I', ?_, erdos1011_decode_encode I'⟩
      rw [List.mem_toFinset, hUactual, List.mem_filter]
      exact ⟨hAU _ hencA, by simp [hAind _ hencA]⟩
    have hU'U : erdos1011DecodeFamily 8 Uactual.toFinset ⊆
        erdos1011DecodeFamily 8
          (erdos1011CapUniverse 8 ell alpha).toFinset := by
      apply erdos1011_decodeFamily_subset_of_mem
      intro I hI
      rw [List.mem_toFinset, hUactual, List.mem_filter] at hI
      exact hI.1
    have hprice := hprice' _ hP'U' hU'U a b
    have hval : Erdos1011.Packing.Uniform.value
          (erdos1011DecodeFamily 8 Uactual.toFinset) R' J' a b =
        erdos1011Row Uactual R J a b := by
      have h1 := erdos1011_value_eq_row
        (u := Uactual) (r := R) (j := J)
        ((erdos1011_capUniverse_nodup 8 ell alpha).filter _)
        (fun I hI => by
          have hIu : I ∈ erdos1011CapUniverse 8 ell alpha := by
            rw [hUactual, List.mem_filter] at hI
            exact hI.1
          have h := (erdos1011_mem_capUniverse hIu).1
          omega)
        erdos1011_weight16_eq_card_decode_8
        (erdos1011_encode_lt 8 R') (erdos1011_encode_lt 8 J') a b
      rwa [hdecodeR, hdecodeJ] at h1
    have hsumdiff : ∀ L : List Nat,
        ((L.filter (fun I =>
            erdos1011LPKilled 8 ell E I = 0)).map
          (fun I => (erdos1011Residue R J a b I : Int))).sum =
        (L.map (fun I =>
            (erdos1011Residue R J a b I : Int))).sum -
          (L.map (fun I =>
            (erdos1011Residue R J a b I : Int) *
              erdos1011LPKilled 8 ell E I)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons I L ih =>
          by_cases hk : erdos1011LPKilled 8 ell E I = 0
          · simp only [List.filter_cons, List.map_cons,
              List.sum_cons]
            rw [if_pos (by simp [hk])]
            simp only [List.map_cons, List.sum_cons, ih, hk]
            ring
          · have hk1 : erdos1011LPKilled 8 ell E I = 1 := by
              have h0 := erdos1011_killed_nonneg 8 ell E I
              have h1 := erdos1011_killed_le_one 8 ell E I
              omega
            simp only [List.filter_cons, List.map_cons,
              List.sum_cons]
            rw [if_neg (by simp [hk]), ih, hk1]
            ring
    have hrowdiff : (erdos1011Row Uactual R J a b : Int) =
        (erdos1011Row (erdos1011CapUniverse 8 ell alpha)
          R J a b : Int) -
          ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
            (erdos1011Residue R J a b I : Int) *
              erdos1011LPKilled 8 ell E I)).sum := by
      rw [erdos1011_row_eq, erdos1011_row_eq]
      simp only [Nat.cast_add]
      rw [← erdos1011_sum_map_natCast_int Uactual (erdos1011Residue R J a b),
        ← erdos1011_sum_map_natCast_int (erdos1011CapUniverse 8 ell alpha)
          (erdos1011Residue R J a b), hUactual, hsumdiff]
      ring
    have hweightP : erdos1011Weight P =
        (Erdos1011.supportWeight P' : Int) :=
      erdos1011_weight_encode_image P'
    omega
  · exact erdos1011_surplus_le_weight_sub_slack A B P hPA hDC.1

#print axioms erdos1011_exists_tight_package_mask
