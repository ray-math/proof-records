import ProofLab.Erdos1011FarkasTree
import ProofLab.Erdos1011Pricing

/- Erdős #1011 structured MILP 시스템의 Lean 생성 정의 (2026-12-20).

pricing40.py의 structured_infeasible2 인코딩을 Lean 정의로 옮긴
것이다. 잔여 모델 (s, 간선 목록 E)과 등호 구조 파라미터
(t = surplus 목표값, S = tight 합집합, W' = weight(P),
F' = S 밖에 있는 B 원소 목록과 그 초과분 exc, capA/capB = 족 크기
상한)를 받아 선형 시스템 행 목록과 변수 상한 목록을 만든다.
변수: x = A 지시변수, z = B 지시변수, pp = P 지시변수 (각 m개,
m = |U|, U = 잔여 그래프의 비어 있지 않은 독립집합족), 초과분이
남으면 (r > 0) S 안 B 원소들의 초과변수.

행 생성은 모델 데이터 (인덱스, 독립집합 마스크, 교차 인덱스 목록,
크기) 목록을 한 번 훑는 형태로 구현한다. 커널 decide에서는
let으로 묶인 식이 사용처마다 다시 평가되므로, U[i]! 같은 목록
인덱싱과 독립집합족 재계산을 케이스마다 반복하면 s=10 케이스
하나에 수 분이 든다. 생성 파일은 모델 데이터를 리터럴로 제시하고
모델당 한 번 erdos1011ModelDataOfU와 같음을 decide로 확인한 뒤,
케이스마다 erdos1011StructuredRowsData에 리터럴 데이터를 넣어
단일 패스 Farkas 검증기(Erdos1011FarkasTree.lean)로 검사한다.
아래 따름정리가 그 검사를 이 파일의 structured 시스템
infeasibility로 연결한다. 반례 족 (A,B,P)에서 배정을 만드는
접합 증명은 아직 없다 (notes의 빠진 연결 목록 참조).
-/

/-- proper 3-채색 전부 (색 목록, 정점 순서). -/
def erdos1011Colourings (s : Nat) (edges : List (Nat × Nat)) :
    List (List Nat) :=
  (List.range (3 ^ s)).filterMap fun k =>
    let c := (List.range s).map fun v => (k / 3 ^ v) % 3
    if edges.all (fun e => c[e.1]! != c[e.2]!) then some c else none

/-- 채색 c에서 rainbow인 지지집합들의 인덱스 마스크 (보조 재귀:
U 목록을 한 번 훑는다). -/
def erdos1011RainbowMaskAux (s : Nat) (c : List Nat) :
    List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | I :: rest, i, acc =>
      let has := fun col =>
        (List.range s).any fun v => I.testBit v && c[v]! == col
      erdos1011RainbowMaskAux s c rest (i + 1)
        (if has 0 && has 1 && has 2 then acc + 2 ^ i else acc)

/-- 채색 c에서 rainbow인 지지집합들의 인덱스 마스크. -/
def erdos1011RainbowMask (s : Nat) (U : List Nat) (c : List Nat) : Nat :=
  erdos1011RainbowMaskAux s c U 0 0

/-- 중복 제거 (구조적 재귀: 커널 decide가 축소할 수 있어야 한다.
List.eraseDup/mergeSort는 well-founded 재귀라 커널이 못 푼다). -/
def erdos1011Dedup : List Nat → List Nat
  | [] => []
  | a :: rest => a :: (erdos1011Dedup rest).filter (· != a)

/-- (크기, 마스크) 순 삽입 정렬. -/
def erdos1011InsertMask (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: rest =>
    if erdos1011Weight16 a < erdos1011Weight16 b ||
        (erdos1011Weight16 a == erdos1011Weight16 b && a ≤ b) then
      a :: b :: rest
    else
      b :: erdos1011InsertMask a rest

def erdos1011SortMasks : List Nat → List Nat
  | [] => []
  | a :: rest => erdos1011InsertMask a (erdos1011SortMasks rest)

/-- 포함-극소 rainbow 족 마스크들 (크기, 마스크 순 정렬). -/
def erdos1011RainbowFamilies (s : Nat) (edges : List (Nat × Nat))
    (U : List Nat) : List Nat :=
  let fams := erdos1011Dedup ((erdos1011Colourings s edges).map
    (erdos1011RainbowMask s U))
  let sorted := erdos1011SortMasks fams
  sorted.filter fun m =>
    !(sorted.any fun k => k != m && (m ||| k) == m)

/-- 모델 데이터: (인덱스 i, 독립집합 마스크 U[i], U[i]와 교차하는
인덱스 목록, |U[i]|)의 목록. -/
abbrev Erdos1011ModelData := List (Nat × Nat × List Nat × Nat)

/-- Ui와 교차하는 U 원소들의 인덱스 목록. -/
def erdos1011InterOf (Ui : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | Uj :: rest, j =>
      if Ui &&& Uj != 0 then j :: erdos1011InterOf Ui rest (j + 1)
      else erdos1011InterOf Ui rest (j + 1)

def erdos1011ModelDataAux (Ufull : List Nat) :
    List Nat → Nat → Erdos1011ModelData
  | [], _ => []
  | Ui :: rest, i =>
      (i, Ui, erdos1011InterOf Ui Ufull 0, erdos1011Weight16 Ui) ::
        erdos1011ModelDataAux Ufull rest (i + 1)

/-- 독립집합족 U에서 모델 데이터를 만든다. -/
def erdos1011ModelDataOfU (U : List Nat) : Erdos1011ModelData :=
  erdos1011ModelDataAux U U 0

theorem erdos1011_modelDataAux_length (Ufull U : List Nat) (i : Nat) :
    (erdos1011ModelDataAux Ufull U i).length = U.length := by
  induction U generalizing i with
  | nil => rfl
  | cons Ui rest ih => simp [erdos1011ModelDataAux, ih]

theorem erdos1011_modelDataOfU_length (U : List Nat) :
    (erdos1011ModelDataOfU U).length = U.length :=
  erdos1011_modelDataAux_length U U 0

/-- structured 시스템의 행 목록 (모델 데이터 버전). 행 순서와
계수 순서는 scripts/erdos1011/farkas41.py의 structured_rows와
거울처럼 같아야 인증서 행 인덱스가 맞는다. m은 data.length여야
한다 (따름정리의 가정). -/
def erdos1011StructuredRowsData (s : Nat) (data : Erdos1011ModelData)
    (m : Nat)
    (fams : List Nat)
    (t S Wprime : Nat) (Fprime : List Nat) (excF : List Nat)
    (capA capB : Nat) : List Erdos1011Row :=
  let r := (Wprime - t) - excF.sum
  let subS := data.filterMap fun d =>
    if (d.2.1 ^^^ (d.2.1 &&& S)) == 0 then some d.1 else none
  let subSMask := data.foldl (fun acc d =>
    if (d.2.1 ^^^ (d.2.1 &&& S)) == 0 then acc + 2 ^ d.1 else acc) 0
  let M : Int := max (max m capA) capB
  let big : Option Int := none
  let dcRows := data.flatMap fun d =>
    [⟨(d.1, (d.2.2.2 : Int)) ::
        d.2.2.1.map (fun j => (m + j, (-1 : Int))), big, some 0⟩,
     ⟨(d.2.2.1.map (fun j => (j, (-1 : Int)))) ++
        [(m + d.1, (d.2.2.2 : Int))], big, some 0⟩,
     ⟨d.2.2.1.map (fun j => (m + j, (1 : Int))), big, some capB⟩,
     ⟨d.2.2.1.map (fun j => (j, (1 : Int))), big, some capA⟩]
  let capRows :=
    [⟨data.map (fun d => (d.1, (1 : Int))), big, some capA⟩,
     ⟨data.map (fun d => (m + d.1, (1 : Int))), big, some capB⟩,
     ⟨data.map (fun d => (d.1, (d.2.2.2 : Int))), some t, big⟩,
     ⟨data.map (fun d => (m + d.1, (d.2.2.2 : Int))), some t, big⟩]
  let coverageRows := (List.range s).flatMap fun v =>
    [⟨data.filterMap (fun d =>
        if d.2.1.testBit v then some (d.1, (1 : Int)) else none),
        some 1, big⟩,
     ⟨data.filterMap (fun d =>
        if d.2.1.testBit v then some (m + d.1, (1 : Int)) else none),
        some 1, big⟩]
  let rainbowRows := fams.flatMap fun fam =>
    let idxs := (List.range m).filter fun i => fam.testBit i
    [⟨idxs.map (fun i => (i, (1 : Int))), some 1, big⟩,
     ⟨idxs.map (fun i => (m + i, (1 : Int))), some 1, big⟩]
  let pRows := data.map fun d =>
    (⟨[(d.1, (-1 : Int)), (2 * m + d.1, 1)], big, some 0⟩ : Erdos1011Row)
  let weightRow :=
    [⟨data.map (fun d => (2 * m + d.1, (d.2.2.2 : Int))),
      some Wprime, some Wprime⟩]
  let tightRows := data.flatMap fun d =>
    let hits := d.2.2.1.map (fun i => (2 * m + i, (1 : Int)))
    let dominate : Erdos1011Row :=
      ⟨(m + d.1, -(d.2.2.2 : Int)) :: hits, some 0, big⟩
    match (Fprime.zip excF).lookup d.2.1 with
    | some exc =>
      [dominate,
       ⟨[(m + d.1, (1 : Int))], some 1, some 1⟩,
       ⟨hits, some (d.2.2.2 + exc), some (d.2.2.2 + exc)⟩]
    | none =>
      if (d.2.1 ^^^ (d.2.1 &&& S)) != 0 then
        [dominate, ⟨[(m + d.1, (1 : Int))], some 0, some 0⟩]
      else if r == 0 then
        [dominate,
         ⟨(m + d.1, M) :: hits, big, some (d.2.2.2 + M)⟩]
      else
        let ej := 3 * m + (subS.findIdx (· == d.1))
        [dominate,
         ⟨(m + d.1, -M) :: (d.2.2.1.map
            (fun i => (2 * m + i, (-1 : Int)))) ++ [(ej, 1)],
          some (-(d.2.2.2 : Int) - M), big⟩,
         ⟨(m + d.1, (d.2.2.2 : Int) + M) :: (d.2.2.1.map
            (fun i => (2 * m + i, (-1 : Int)))) ++ [(ej, 1)],
          big, some M⟩,
         ⟨[(m + d.1, -(r : Int)), (ej, 1)], big, some 0⟩]
  let excessRow :=
    if r == 0 then []
    else [⟨(List.range subS.length).map
      (fun k => (3 * m + k, (1 : Int))), some r, some r⟩]
  let coverSRows := ((List.range s).filter fun v => S.testBit v).map
    fun v =>
      (⟨data.filterMap (fun d =>
          if (d.2.1 ^^^ (d.2.1 &&& S)) == 0 && d.2.1.testBit v then
            some (m + d.1, (1 : Int))
          else none), some 1, big⟩ : Erdos1011Row)
  let equalityRows := data.map fun d =>
    (⟨(d.1, M - d.2.2.2) ::
        (d.2.2.1.map (fun j => (m + j, (1 : Int)))) ++
        [(2 * m + d.1, -M)], big, some M⟩ : Erdos1011Row)
  let minimalRows := data.map fun d =>
    (⟨((d.2.2.1.filter fun j => subSMask.testBit j).map
        (fun j => (m + j, (1 : Int)))) ++
        [(2 * m + d.1, (-1 : Int))], some 0, big⟩ : Erdos1011Row)
  dcRows ++ capRows ++ coverageRows ++ rainbowRows ++ pRows ++
    weightRow ++ tightRows ++ excessRow ++ coverSRows ++
    equalityRows ++ minimalRows

/-- structured 시스템의 변수 상한 목록 (모델 데이터 버전). -/
def erdos1011StructuredUbData (data : Erdos1011ModelData) (m : Nat)
    (t S Wprime : Nat) (excF : List Nat) : List Nat :=
  let r := (Wprime - t) - excF.sum
  let subSlen := (data.filter fun d =>
    (d.2.1 ^^^ (d.2.1 &&& S)) == 0).length
  (List.replicate (3 * m) 1) ++
    (if r == 0 then [] else List.replicate subSlen r)

/-- structured 시스템의 행 목록. s는 잔여 크기이며, 행 생성은
모델 데이터를 거쳐 이뤄진다. -/
def erdos1011StructuredRowsWithFams (s : Nat) (edges : List (Nat × Nat))
    (fams : List Nat)
    (t S Wprime : Nat) (Fprime : List Nat) (excF : List Nat)
    (capA capB : Nat) : List Erdos1011Row :=
  erdos1011StructuredRowsData s
    (erdos1011ModelDataOfU (erdos1011IndepMasks s edges))
    (erdos1011IndepMasks s edges).length
    fams t S Wprime Fprime excF capA capB

/-- structured 시스템의 변수 상한 목록. -/
def erdos1011StructuredUb (s : Nat) (edges : List (Nat × Nat))
    (t S Wprime : Nat) (excF : List Nat) : List Nat :=
  erdos1011StructuredUbData
    (erdos1011ModelDataOfU (erdos1011IndepMasks s edges))
    (erdos1011IndepMasks s edges).length
    t S Wprime excF

/-- rainbow 족까지 생성하는 전체 structured 시스템. -/
def erdos1011StructuredRows (s : Nat) (edges : List (Nat × Nat))
    (t S Wprime : Nat) (Fprime : List Nat) (excF : List Nat)
    (capA capB : Nat) : List Erdos1011Row :=
  erdos1011StructuredRowsWithFams s edges
    (erdos1011RainbowFamilies s edges (erdos1011IndepMasks s edges))
    t S Wprime Fprime excF capA capB

/-- 검증기 연결: 리터럴 모델 데이터에 대한 단일 패스 Farkas
검사가 통과하면 structured 시스템을 만족하는 배정은 없다.
cert는 행 인덱스 오름차순, bcert는 변수 인덱스 오름차순이어야
한다 (아니면 검사가 실패한다). -/
theorem erdos1011_structured_infeasible_of_check
    {s : Nat} {edges : List (Nat × Nat)} {fams : List Nat}
    {t S Wprime : Nat} {Fprime : List Nat} {excF : List Nat}
    {capA capB : Nat}
    {U : List Nat} {data : Erdos1011ModelData} {m : Nat}
    (d : Nat) (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hU : U = erdos1011IndepMasks s edges)
    (hdata : data = erdos1011ModelDataOfU U)
    (hm : m = data.length)
    (hcheck : erdos1011FarkasCheckTree d
      (erdos1011StructuredRowsData s data m fams t S Wprime Fprime excF
        capA capB)
      (erdos1011StructuredUbData data m t S Wprime excF)
      cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011StructuredRowsWithFams s edges fams t S
      Wprime Fprime excF capA capB, r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb s edges t S Wprime
        excF).length →
      0 ≤ x j ∧ x j ≤
        ((erdos1011StructuredUb s edges t S Wprime excF)[j]?.getD 0 :
          Int))
    (hidx : ∀ r ∈ erdos1011StructuredRowsWithFams s edges fams t S
      Wprime Fprime excF capA capB, ∀ p ∈ r.coeffs, p.1 < 2 ^ d) :
    False := by
  subst hU
  subst hdata
  have hm' : m = (erdos1011IndepMasks s edges).length := by
    rw [hm, erdos1011_modelDataOfU_length]
  subst hm'
  exact erdos1011_farkasTree_sound _ _ _ _ _ x hcheck hidx hrows hbounds

/-- 검증기 연결 (분기 잎용): structured 행 뒤에 분기 행(extra)을
붙인 시스템에 대한 검사가 통과하면, structured 행과 분기 행을
모두 만족하는 배정은 없다. -/
theorem erdos1011_structured_infeasible_of_check_append
    {s : Nat} {edges : List (Nat × Nat)} {fams : List Nat}
    {t S Wprime : Nat} {Fprime : List Nat} {excF : List Nat}
    {capA capB : Nat}
    {U : List Nat} {data : Erdos1011ModelData} {m : Nat}
    (d : Nat) (extra : List Erdos1011Row)
    (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hU : U = erdos1011IndepMasks s edges)
    (hdata : data = erdos1011ModelDataOfU U)
    (hm : m = data.length)
    (hcheck : erdos1011FarkasCheckTree d
      (erdos1011StructuredRowsData s data m fams t S Wprime Fprime excF
        capA capB ++ extra)
      (erdos1011StructuredUbData data m t S Wprime excF)
      cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011StructuredRowsWithFams s edges fams t S
      Wprime Fprime excF capA capB ++ extra, r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredUb s edges t S Wprime
        excF).length →
      0 ≤ x j ∧ x j ≤
        ((erdos1011StructuredUb s edges t S Wprime excF)[j]?.getD 0 :
          Int))
    (hidx : ∀ r ∈ erdos1011StructuredRowsWithFams s edges fams t S
      Wprime Fprime excF capA capB ++ extra, ∀ p ∈ r.coeffs,
      p.1 < 2 ^ d) :
    False := by
  subst hU
  subst hdata
  have hm' : m = (erdos1011IndepMasks s edges).length := by
    rw [hm, erdos1011_modelDataOfU_length]
  subst hm'
  exact erdos1011_farkasTree_sound _ _ _ _ _ x hcheck hidx hrows hbounds
