import ProofLab.Erdos1011FarkasTree
import ProofLab.Erdos1011Pricing
import ProofLab.Erdos1011RainbowSlack

/- Erdős #1011, n=42/43 대표 나쁜 행 LP/Farkas 인증서 인프라
(2026-12-20).

잔여 케이스 (s, ℓ, α cap, allowance, emax, 외곽 제한)와 나쁜 행
(R,J)에 대해, 가격 행이 slack t에서도 실패하고 rainbow cover
족 크기가 t-1 이하인 반례를 선형 시스템으로 인코딩한다.
변수 코드는 다음과 같다.

* x 간선 변수: 코드 10*i+j (i<j, 사이클 간선이 아닌 쌍)
* k_I 변수: 코드 100+I (I는 α-cap 사이클 universe 마스크,
  I가 추가 간선을 포함하면 1)
* f_I 변수: 코드 1124+I (t≥2일 때 rainbow cover 족 지시변수)

행은 삼각형 없음, α cap, 간선 수, 외곽 제한, k_I 정의,
가격 격자 전체에 대한 행 실패, rainbow 독립집합 존재, 그리고
t≥2일 때 cover 족의 독립성·보완 덮개·critical 채색 덮개이다.
잎마다 Farkas 인증서를 단일 패스 검증기로 검사하면 그 잎의
분기 조건 아래에서는 반례 배정이 없음을 얻는다.

가격 실패 임계값 주의 (2026-12-20 정정): t는 min rainbow
cover m에 대해 t=m+1로 잡는 값이다. 반례(e+surplus≥allow+1,
slack≥m)에서는 행 값+2e≥2·allow+2m+2=2·allow+2t이므로
가격 행은 이 임계값으로 인코딩해야 한다. 종전 인코딩
(2·allow+2t+2, cover≤t-1)은 1만큼 약해서 접합에서
surplus≤q+1까지밖에 주지 못했다. 따라서 종전 인코딩으로
생성된 잎 인증서 파일들(Erdos1011LPs8l7 등)은 이 정의와
맞지 않으며 재생성이 필요하다. 또 닫는 사이클 간선
(0,ℓ-1)은 후보 쌍에 들어가므로, 배정에서는 그 변수를
0으로 두는 행을 명시한다 (실제 간선 수는 ℓ+후보 간선 수).

이 파일은 행 생성 정의와 잎 래퍼, 가격 행 대수까지를 담는다.
그래프/족에서 배정을 만들어 행 만족을 보이는 접합, 대표 행
수송, 갈래 조립은 후속 작업이다. 인증서 생성은
scripts/erdos1011/lp43_42.py가 맡는다. -/

/-- 사이클 간선인가 (ℓ-cycle, 정점 0..ℓ-1). -/
def erdos1011IsCyclePair (ell i j : Nat) : Bool :=
  j < ell && (j = i + 1 || (i = ell - 1 && j = 0))

/-- 후보 간선 쌍: i<j이고 사이클 간선이 아닌 쌍. 현(chord) 포함. -/
def erdos1011CandPairs (s ell : Nat) : List (Nat × Nat) :=
  (List.range s).flatMap fun i =>
    (List.range s).filterMap fun j =>
      if i < j && !erdos1011IsCyclePair ell i j then some (i, j)
      else none

/-- α-cap 사이클 universe: 비어 있지 않고 사이클 독립이며
크기 ≤ α인 마스크. -/
def erdos1011CapUniverse (s ell alpha : Nat) : List Nat :=
  (List.range (2 ^ s)).filter fun m =>
    m != 0 && erdos1011Weight16 m ≤ alpha &&
      (List.range ell).all
        (fun i => !(m.testBit i &&
          m.testBit (if i + 1 < ell then i + 1 else 0)))

/-- rainbow cover 후보: R 안에 들어가지 않는 universe 원소. -/
def erdos1011CoverCandidates (s ell alpha R : Nat) : List Nat :=
  (erdos1011CapUniverse s ell alpha).filter fun I => I &&& ((2 ^ s - 1) ^^^ R) != 0

/-- 채색 목록: 길이 s, 값 <3, 사이클에서 proper, 색 순열 대표. -/
def erdos1011ColouringLists : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
      (erdos1011ColouringLists n).flatMap fun col =>
        [0, 1, 2].map fun c => col ++ [c]

def erdos1011IsRainbowMask (s I : Nat) (col : List Nat) : Bool :=
  [0, 1, 2].all fun c =>
    (List.range s).any fun v => I.testBit v && col[v]! == c

def erdos1011LPCoverRows (s ell R t : Nat)
    (U : List Nat) (cand : List (Nat × Nat))
    (Fs : List Nat) : List Erdos1011Row :=
  match t with
  | 0 => []
  | 1 => []
  | _ + 2 =>
    ⟨Fs.map (fun I => (1124 + I, (1 : Int))), none,
        some ((t : Int) - 1)⟩ ::
      (Fs.map fun I =>
        ⟨[(1124 + I, (1 : Int)), (100 + I, (1 : Int))],
          none, some 1⟩) ++
      ((List.range s).filterMap fun v =>
        if R.testBit v then none
        else some ⟨(Fs.filter (fun I => I.testBit v)).map
          (fun I => (1124 + I, (-1 : Int))), none, some (-1)⟩) ++
      ((erdos1011ColouringLists s).filterMap fun col =>
        let properCycle := (List.range ell).all fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!
        let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          fun perm =>
            decide (col ≤ col.map (fun c => perm[c]!))
        if properCycle && canonical then
          let rainbow := U.filter
            (fun I => erdos1011IsRainbowMask s I col)
          if rainbow.isEmpty then none
          else
            let sub := rainbow.filter (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)
            some ⟨(rainbow.filterMap (fun I =>
                  if I &&& ((2 ^ s - 1) ^^^ R) = 0 then none
                  else some (1124 + I, (-1 : Int)))) ++
                (cand.filter (fun e =>
                  col[e.1]! == col[e.2]!)).map
                  (fun e => (10 * e.1 + e.2, (-1 : Int))) ++
                sub.map (fun I => (100 + I, (1 : Int))),
              none, some ((sub.length : Int) - 1)⟩
        else none)

def erdos1011LPRainbowRows (s ell : Nat)
    (U : List Nat) (cand : List (Nat × Nat)) :
    List Erdos1011Row :=
  (erdos1011ColouringLists s).filterMap fun col =>
    let properCycle := (List.range ell).all fun i =>
      col[i]! != col[if i + 1 < ell then i + 1 else 0]!
    let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
        [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
      fun perm =>
        decide (col ≤ col.map (fun c => perm[c]!))
    if properCycle && canonical then
      let rainbow := U.filter
        (fun I => erdos1011IsRainbowMask s I col)
      if rainbow.isEmpty then none
      else
        some ⟨(cand.filter (fun e =>
              col[e.1]! == col[e.2]!)).map
              (fun e => (10 * e.1 + e.2, (-1 : Int))) ++
            rainbow.map (fun I => (100 + I, (1 : Int))),
          none, some ((rainbow.length : Int) - 1)⟩
    else none

/-- LP 행 생성. ext: 0=제한 없음, 1=외곽 edgeless, 2=외곽 star. -/
def erdos1011LPRows (s ell alpha allow emax ext R J t : Nat) :
    List Erdos1011Row :=
  let cand := erdos1011CandPairs s ell
  let U := erdos1011CapUniverse s ell alpha
  let Fs := match t with
    | 0 => []
    | 1 => []
    | _ + 2 => erdos1011CoverCandidates s ell alpha R
  let code : Nat × Nat → Nat := fun e => 10 * e.1 + e.2
  let triRows := (List.range s).flatMap fun a =>
    (List.range s).flatMap fun b =>
      (List.range s).filterMap fun c =>
        if a < b && b < c then
          let pairs := [(a, b), (a, c), (b, c)]
          let coeffs := pairs.filterMap fun e =>
            if erdos1011IsCyclePair ell e.1 e.2 then none
            else some (code e, (1 : Int))
          let cycCnt := pairs.countP
            (fun e => erdos1011IsCyclePair ell e.1 e.2)
          some ⟨coeffs, none, some (2 - (cycCnt : Int))⟩
        else none
  let alphaRows := (List.range (2 ^ s)).filterMap fun S =>
    if erdos1011Weight16 S = alpha + 1 &&
        (List.range ell).all (fun i =>
          !(S.testBit i &&
            S.testBit (if i + 1 < ell then i + 1 else 0))) then
      some ⟨(cand.filter (fun e =>
              S.testBit e.1 && S.testBit e.2)).map
            (fun e => (code e, (-1 : Int))), none, some (-1)⟩
    else none
  let ecountRow : Erdos1011Row :=
    ⟨cand.map (fun e => (code e, (1 : Int))), none,
      some ((emax : Int) - ell)⟩
  let extRows : List Erdos1011Row :=
    if ext = 1 then
      (cand.filter (fun e => ell ≤ e.1)).map fun e =>
        ⟨[(code e, (1 : Int))], none, some 0⟩
    else if ext = 2 then
      let extpairs := cand.filter (fun e => ell ≤ e.1)
      extpairs.flatMap fun e =>
        extpairs.filterMap fun f =>
          if e.1 < f.1 && e.1 ≠ f.1 && e.1 ≠ f.2 &&
              e.2 ≠ f.1 && e.2 ≠ f.2 then
            some ⟨[(code e, (1 : Int)), (code f, (1 : Int))],
              none, some 1⟩
          else none
    else []
  let kRows := U.flatMap fun I =>
    let opts := cand.filter (fun e =>
      I.testBit e.1 && I.testBit e.2)
    ⟨(100 + I, (1 : Int)) ::
        opts.map (fun e => (code e, (-1 : Int))), none, some 0⟩ ::
      opts.map (fun e =>
        ⟨[(code e, (1 : Int)), (100 + I, (-1 : Int))],
          none, some 0⟩)
  let priceRows := (List.range 11).flatMap fun a =>
    (List.range 21).map fun b =>
      let total := (U.map (erdos1011Residue R J a b)).sum
      let base := erdos1011Weight16 J *
        (b + a * erdos1011Weight16 (erdos1011Outside R J))
      let rhs : Int := (base : Int) + total + 2 * ell -
        (2 * allow + 2 * t)
      ⟨(U.filterMap (fun I =>
          let ex := erdos1011Residue R J a b I
          if ex = 0 then none
          else some (100 + I, (ex : Int)))) ++
        cand.map (fun e => (code e, (-2 : Int))),
        none, some rhs⟩
  let jRows := (cand.filter (fun e =>
    J.testBit e.1 && J.testBit e.2)).map fun e =>
      ⟨[(code e, (1 : Int))], none, some 0⟩
  let closeRow : Erdos1011Row :=
    ⟨[(ell - 1, (1 : Int))], none, some 0⟩
  triRows ++ alphaRows ++ [ecountRow] ++ extRows ++ kRows ++
    priceRows ++ jRows ++ [closeRow] ++
    erdos1011LPRainbowRows s ell U cand ++
    erdos1011LPCoverRows s ell R t U cand Fs

/-- 변수 상한: 코드 < 2148, 전부 1. -/
def erdos1011LPUb : List Nat := List.replicate 2148 1

/-- Farkas 잎 래퍼: 행+분기 행 인증서 검사가 통과하면
그 행들을 만족하는 배정은 없다. -/
theorem erdos1011_lp_leaf_infeasible
    {s ell alpha allow emax ext R J t : Nat}
    (branch : List Erdos1011Row)
    (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hcheck : erdos1011FarkasCheckTree 12
      (erdos1011LPRows s ell alpha allow emax ext R J t ++ branch)
      erdos1011LPUb cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows s ell alpha allow emax ext R J t
        ++ branch, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows s ell alpha allow emax ext R J t
        ++ branch, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_farkasTree_sound 12 _ erdos1011LPUb cert bcert x
    hcheck hidx hrows
  intro j hj
  have hj2148 : j < 2148 := by
    change j < (List.replicate 2148 1).length at hj
    rwa [List.length_replicate] at hj
  have h := hbounds j hj2148
  refine ⟨h.1, ?_⟩
  have hget : erdos1011LPUb[j]? = some 1 := by
    unfold erdos1011LPUb
    rw [List.getElem?_replicate]
    simp [hj2148]
  rw [hget]
  simpa using h.2

#print axioms erdos1011_lp_leaf_infeasible
