import ProofLab.Erdos1011PricingLP

/- Erdős #1011, n=42/43 s=8 실패 5타입 등호 구조 시스템의
행 생성 정의 (2026-12-21 착수, 빌드 검증 전).

scripts/erdos1011/s8eq42.py의 nocap 형태를 Lean 행 목록으로
옮긴 것이다. 변수 코드는 기존 LP 코드(x 간선 <100, k_I=100+I,
f_I=1124+I, I<256)에 이어 붙인다.

* a_I (A 족 지시): 2148+I
* b_I (B 족 지시): 2404+I
* p_I (P 족 지시): 2660+I
* exc_I (초과분 hits_P(I)-|I|, I∈B일 때; 아니면 0): 2916+I
* q_I (non-tight 지시): 3172+I

전부 3428 미만이라 FarkasTree 깊이 12(4096)로 검사할 수 있다.
exc 변수만 상한이 smax이고 나머지는 1이다.

행 그룹 순서는 s8eq42.py와 같다: base(LP 행), ak, dc, cov,
rainAB, Psub, Pdom, Pmin, BcovR, exc, exc 꼬리(q 덮개+critical
채색), surplus, bJ, Wcap, singcap, priceW. 단 두 가지를 고쳤다.

1. full(R=255) 타입의 Σexc=0 행은 뺐다. tight 합집합이 전체여도
   slack이 0일 이유는 없어서(비-tight B 원소가 있을 수 있다)
   그 행은 경우 나누기(slack=0 / slack≥1) 없이는 무효하다.
   빼도 full 2타입은 MILP infeasible이고 분기 잎은
   ℓ5 39→78개, ℓ7 13→23개로 늘어난다 (2026-12-21 재측정).
   대신 q critical 행은 full에서도 그대로 둔다 (이 타입들에서는
   critical 채색이 없어 행이 0개라 개수가 같다).
2. base 행은 Python이 아니라 Lean erdos1011LPRows를 쓴다.
   차이는 J 독립 행 6개뿐이다 (Python은 변수 상한 0으로 처리).
   따라서 잎 Farkas 인증서는 이 행 목록 기준으로 재생성해야
   하며, s8eq42.py의 잎 수(합 160, 위 정정 후 209)는 그대로
   옮겨지지 않는다.

priceW 행은 Python과 같이 행 값이 최솟값+6 이내인 가격만 넣는다.
의미론적으로는 모든 가격에서 성립하는 부등식이라 필터는
잎 수 최적화일 뿐이다.

이 파일은 행 생성과 잎 래퍼까지다. 배정 접합은
Erdos1011S8EqSemantic, P/R/J(최대 tight) 패키지는
Erdos1011S8EqPrice 참조. 대표형 수송과 잎 인증서 생성·검사는
후속이다. -/

/-- a_I 변수 코드 (A 족 지시). -/
def erdos1011S8EqACode (I : Nat) : Nat := 2148 + I

/-- b_I 변수 코드 (B 족 지시). -/
def erdos1011S8EqBCode (I : Nat) : Nat := 2404 + I

/-- p_I 변수 코드 (P 족 지시). -/
def erdos1011S8EqPCode (I : Nat) : Nat := 2660 + I

/-- exc_I 변수 코드 (초과분). -/
def erdos1011S8EqExcCode (I : Nat) : Nat := 2916 + I

/-- q_I 변수 코드 (non-tight 지시). -/
def erdos1011S8EqQCode (I : Nat) : Nat := 3172 + I

/-- 변수 상한 목록: 코드 <3428, exc 블록만 smax, 나머지 1. -/
def erdos1011S8EqUb (smax : Nat) : List Nat :=
  (List.range 3428).map fun j =>
    if 2916 ≤ j ∧ j < 3172 then smax else 1

theorem erdos1011_s8eqUb_length (smax : Nat) :
    (erdos1011S8EqUb smax).length = 3428 := by
  simp [erdos1011S8EqUb]

theorem erdos1011_s8eqUb_getD (smax j : Nat) :
    (erdos1011S8EqUb smax)[j]?.getD 0 =
      if j < 3428 then
        (if 2916 ≤ j ∧ j < 3172 then smax else 1)
      else 0 := by
  unfold erdos1011S8EqUb
  rw [List.getElem?_map]
  by_cases hj : j < 3428
  · have h : (List.range 3428)[j]? = some j := by simp [hj]
    simp [h, hj]
  · have h : (List.range 3428)[j]? = none := by simp [hj]
    simp [h, hj]

/-- 등호 구조 행 그룹 (base LP 행 제외).
ell: 사이클 길이, alpha: α cap, allow: 허용량(n=42 기준 40),
R: tight 합집합 대표 마스크, J: 최대 크기 tight 원소 대표 마스크,
W: weight(P) 상한(floor(최소 행 값/2)), smax: exc 상한. -/
def erdos1011S8EqEqRows (ell alpha allow R J W smax : Nat) :
    List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let cand := erdos1011CandPairs 8 ell
  let M : Int := U.length
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let inter : Nat → List Nat := fun I =>
    U.filter fun K => I &&& K != 0
  let subR : Nat → Bool := fun K => K &&& ((2 ^ 8 - 1) ^^^ R) = 0
  let akRows : List Erdos1011Row := U.flatMap fun I =>
    [⟨[(erdos1011S8EqACode I, (1 : Int)), (100 + I, (1 : Int))],
        none, some 1⟩,
     ⟨[(erdos1011S8EqBCode I, (1 : Int)), (100 + I, (1 : Int))],
        none, some 1⟩]
  let dcRows : List Erdos1011Row := U.flatMap fun I =>
    [⟨(erdos1011S8EqACode I, sz I) ::
        (inter I).map (fun K => (erdos1011S8EqBCode K, (-1 : Int))),
        none, some 0⟩,
     ⟨(erdos1011S8EqBCode I, sz I) ::
        (inter I).map (fun K => (erdos1011S8EqACode K, (-1 : Int))),
        none, some 0⟩]
  let covRows : List Erdos1011Row := (List.range 8).flatMap fun v =>
    [⟨((U.filter fun I => I.testBit v).map
        fun I => (erdos1011S8EqACode I, (1 : Int))), some 1, none⟩,
     ⟨((U.filter fun I => I.testBit v).map
        fun I => (erdos1011S8EqBCode I, (1 : Int))), some 1, none⟩]
  let rainRows : List Erdos1011Row :=
    (erdos1011ColouringLists 8).flatMap fun col =>
      let properCycle := (List.range ell).all fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!
      let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        fun perm =>
          decide (col ≤ col.map (fun c => perm[c]!))
      let rainbow := U.filter
        (fun I => erdos1011IsRainbowMask 8 I col)
      if properCycle && canonical && !rainbow.isEmpty then
        let mono := (cand.filter fun e =>
          col[e.1]! == col[e.2]!).map
            (fun e => (10 * e.1 + e.2, (1 : Int)))
        [⟨mono ++ rainbow.map
            (fun I => (erdos1011S8EqACode I, (1 : Int))),
            some 1, none⟩,
         ⟨mono ++ rainbow.map
            (fun I => (erdos1011S8EqBCode I, (1 : Int))),
            some 1, none⟩]
      else []
  let psubRows : List Erdos1011Row := U.map fun I =>
    ⟨[(erdos1011S8EqPCode I, (1 : Int)),
      (erdos1011S8EqACode I, (-1 : Int))], none, some 0⟩
  let pdomRows : List Erdos1011Row := U.map fun K =>
    ⟨((inter K).map fun I => (erdos1011S8EqPCode I, (1 : Int))) ++
      [(erdos1011S8EqBCode K, -sz K)], some 0, none⟩
  let pminRows : List Erdos1011Row := U.map fun I =>
    ⟨((U.filter fun K => I &&& K != 0 && subR K).map
        fun K => (erdos1011S8EqBCode K, (1 : Int))) ++
      [(erdos1011S8EqPCode I, (-1 : Int))], some 0, none⟩
  let bcovRows : List Erdos1011Row :=
    (List.range 8).filterMap fun v =>
      if R.testBit v then
        some ⟨((U.filter fun K => subR K && K.testBit v).map
          fun K => (erdos1011S8EqBCode K, (1 : Int))), some 1, none⟩
      else none
  let excRows : List Erdos1011Row := U.flatMap fun K =>
    [⟨(erdos1011S8EqExcCode K, (1 : Int)) ::
        ((inter K).map fun I => (erdos1011S8EqPCode I, (-1 : Int))) ++
        [(erdos1011S8EqBCode K, -M)], some (-sz K - M), none⟩,
     ⟨(erdos1011S8EqExcCode K, (1 : Int)) ::
        ((inter K).map fun I => (erdos1011S8EqPCode I, (-1 : Int))) ++
        [(erdos1011S8EqBCode K, sz K + M)], none, some M⟩,
     ⟨[(erdos1011S8EqExcCode K, (1 : Int)),
       (erdos1011S8EqQCode K, -((max smax 1 : Nat) : Int))],
        none, some 0⟩,
     ⟨[(erdos1011S8EqQCode K, (1 : Int)),
       (erdos1011S8EqExcCode K, (-1 : Int))], none, some 0⟩,
     ⟨[(erdos1011S8EqQCode K, (1 : Int)),
       (erdos1011S8EqBCode K, (-1 : Int))], none, some 0⟩] ++
    (if subR K then []
     else [⟨[(erdos1011S8EqQCode K, (1 : Int)),
       (erdos1011S8EqBCode K, (-1 : Int))], some 0, none⟩])
  let qcovRows : List Erdos1011Row :=
    (List.range 8).filterMap fun v =>
      if R.testBit v then none
      else some ⟨((U.filter fun K => K.testBit v).map
        fun K => (erdos1011S8EqQCode K, (1 : Int))), some 1, none⟩
  let qcritRows : List Erdos1011Row :=
    (erdos1011ColouringLists 8).filterMap fun col =>
      let properCycle := (List.range ell).all fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!
      let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        fun perm =>
          decide (col ≤ col.map (fun c => perm[c]!))
      let rainbow := U.filter
        (fun I => erdos1011IsRainbowMask 8 I col)
      if properCycle && canonical &&
          (rainbow.filter subR).isEmpty then
        some ⟨((cand.filter fun e =>
            col[e.1]! == col[e.2]!).map
              (fun e => (10 * e.1 + e.2, (1 : Int)))) ++
          rainbow.map (fun I => (erdos1011S8EqQCode I, (1 : Int))),
          some 1, none⟩
      else none
  let surplusRow : Erdos1011Row :=
    ⟨(U.map fun I => (erdos1011S8EqPCode I, sz I)) ++
      (U.map fun K => (erdos1011S8EqExcCode K, (-1 : Int))) ++
      (cand.map fun e => (10 * e.1 + e.2, (1 : Int))),
      some ((allow : Int) + 1 - ell), none⟩
  let bJRow : Erdos1011Row :=
    ⟨[(erdos1011S8EqBCode J, (1 : Int))], some 1, some 1⟩
  let wcapRow : Erdos1011Row :=
    ⟨U.map (fun I => (erdos1011S8EqPCode I, sz I)),
      none, some (W : Int)⟩
  let singcapRows : List Erdos1011Row :=
    (List.range 8).filterMap fun v =>
      if R.testBit v && !J.testBit v then
        some ⟨((U.filter fun I => I.testBit v).map
          fun I => (erdos1011S8EqPCode I, (1 : Int))),
          none, some (sz J)⟩
      else none
  let best : Nat := ((List.range 11).flatMap fun a =>
    (List.range 21).map fun b => erdos1011Row U R J a b).foldr
      min 1000000
  let priceWRows : List Erdos1011Row :=
    (List.range 11).flatMap fun a =>
      (List.range 21).filterMap fun b =>
        if erdos1011Row U R J a b ≤ best + 6 then
          some ⟨(U.map fun I =>
              (erdos1011S8EqPCode I, 2 * sz I)) ++
            (U.filterMap fun I =>
              if erdos1011Residue R J a b I = 0 then none
              else some (100 + I,
                (erdos1011Residue R J a b I : Int))),
            none, some (erdos1011Row U R J a b : Int)⟩
        else none
  akRows ++ dcRows ++ covRows ++ rainRows ++ psubRows ++ pdomRows ++
    pminRows ++ bcovRows ++ excRows ++ qcovRows ++ qcritRows ++
    [surplusRow, bJRow, wcapRow] ++ singcapRows ++ priceWRows

/-- s=8 등호 구조 전체 시스템: base LP 행 + 등호 구조 행.
emax: 잔여 간선 상한, t: slack 임계값(비-full 2, full 1). -/
def erdos1011S8EqRows (ell alpha allow emax R J t W smax : Nat) :
    List Erdos1011Row :=
  erdos1011LPRows 8 ell alpha allow emax 0 R J t ++
    erdos1011S8EqEqRows ell alpha allow R J W smax

/-- Farkas 잎 래퍼: 행+분기 행 인증서 검사가 통과하면
그 행들을 만족하는 배정은 없다. -/
theorem erdos1011_s8eq_leaf_infeasible
    {ell alpha allow emax R J t W smax : Nat}
    (branch : List Erdos1011Row)
    (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hcheck : erdos1011FarkasCheckTree 12
      (erdos1011S8EqRows ell alpha allow emax R J t W smax ++ branch)
      (erdos1011S8EqUb smax) cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax
        ++ branch, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧
      x j ≤ (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows ell alpha allow emax R J t W smax
        ++ branch, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_farkasTree_sound 12 _ (erdos1011S8EqUb smax)
    cert bcert x hcheck hidx hrows
  intro j hj
  rw [erdos1011_s8eqUb_length] at hj
  have h := hbounds j hj
  refine ⟨h.1, ?_⟩
  rw [erdos1011_s8eqUb_getD, if_pos hj]
  by_cases hc : 2916 ≤ j ∧ j < 3172 <;> simp [hc] at h ⊢ <;> omega

#print axioms erdos1011_s8eq_leaf_infeasible
