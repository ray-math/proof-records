import ProofLab.Erdos1011Structured

/- Erdős #1011 structured MILP general 인코딩의 Lean 생성 정의
(2026-12-20, Farkas 전수 파이프라인).

pricing40.py의 structured_general 인코딩을 Lean 정의로 옮긴 것이다.
enum 인코딩(Erdos1011Structured.lean)이 F' = S 밖 B 원소 족을
열거하는 것과 달리, general 인코딩은 비-tight 지시변수 f와
초과변수 exc를 변수로 둔다 (F' 열거 케이스가 40개를 넘는 희소
모델용). 변수: x = A, z = B, pp = P, f = 비-tight B 지시변수,
exc = 초과분 (각 m개, m = |U|).

critical 족(critFams)은 S 안에 rainbow 독립집합이 없는 proper
3-채색들의 포함-극소 rainbow 족이다. F' (f=1인 족)가 critical
채색을 rainbow로 덮어야 한다는 행이 들어간다. 족 리터럴은
witness 채색으로 확인한다 (erdos1011HasRainbowSubset 검사 포함).

행 생성은 enum 인코딩과 마찬가지로 모델 데이터 목록을 한 번
훑는 형태이며, 생성 파일은 리터럴 데이터로 단일 패스 Farkas
검증기를 돌린다. 행 순서·계수 순서는
scripts/erdos1011/farkas40.py의 general_rows와 거울처럼 같아야
인증서 행 인덱스가 맞는다.
-/

/-- 지지집합 I가 채색 c에서 rainbow인가 (세 색 모두 등장). -/
def erdos1011IsRainbow (s : Nat) (I : Nat) (c : List Nat) : Bool :=
  let has := fun col =>
    (List.range s).any fun v => I.testBit v && c[v]! == col
  has 0 && has 1 && has 2

/-- S 안에 든 rainbow 독립집합이 있는가. critical 채색은
이것이 false인 proper 채색이다. U는 독립집합족 리터럴을 받는다
(케이스마다 독립집합족을 다시 계산하지 않기 위해). -/
def erdos1011HasRainbowSubset (s : Nat) (U : List Nat)
    (S : Nat) (c : List Nat) : Bool :=
  U.any fun I =>
    (I ^^^ (I &&& S)) == 0 && erdos1011IsRainbow s I c

/-- general structured 시스템의 행 목록 (모델 데이터 버전).
m은 data.length여야 한다. -/
def erdos1011StructuredGeneralRowsData (s : Nat)
    (data : Erdos1011ModelData) (m : Nat) (fams critFams : List Nat)
    (t S Wprime capA capB : Nat) : List Erdos1011Row :=
  let slack := Wprime - t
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
    let negHits := d.2.2.1.map (fun i => (2 * m + i, (-1 : Int)))
    [⟨(m + d.1, -(d.2.2.2 : Int)) :: hits, some 0, big⟩,
     ⟨(4 * m + d.1, (1 : Int)) :: negHits ++ [(m + d.1, -M)],
      some (-(d.2.2.2 : Int) - M), big⟩,
     ⟨(4 * m + d.1, (1 : Int)) :: negHits ++
        [(m + d.1, (d.2.2.2 : Int) + M)], big, some M⟩,
     ⟨[(4 * m + d.1, (1 : Int)),
        (3 * m + d.1, -(max slack 1 : Int))], big, some 0⟩,
     ⟨[(3 * m + d.1, (1 : Int)), (4 * m + d.1, (-1 : Int))],
      big, some 0⟩,
     ⟨[(3 * m + d.1, (1 : Int)), (m + d.1, (-1 : Int))], big,
      some 0⟩] ++
    (if (d.2.1 ^^^ (d.2.1 &&& S)) != 0 then
       [⟨[(3 * m + d.1, (1 : Int)), (m + d.1, (-1 : Int))],
         some 0, some 0⟩]
     else [])
  let excessRow :=
    [⟨data.map (fun d => (4 * m + d.1, (1 : Int))),
      some slack, some slack⟩]
  let T := ((1 <<< s) - 1) ^^^ S
  let coverRows := (List.range s).flatMap fun v =>
    (if S.testBit v then
       [⟨data.filterMap (fun d =>
           if (d.2.1 ^^^ (d.2.1 &&& S)) == 0 && d.2.1.testBit v then
             some (m + d.1, (1 : Int))
           else none), some 1, big⟩]
     else []) ++
    (if T.testBit v then
       [⟨data.filterMap (fun d =>
           if d.2.1.testBit v then some (3 * m + d.1, (1 : Int))
           else none), some 1, big⟩]
     else [])
  let critRows := critFams.map fun fam =>
    let idxs := (List.range m).filter fun i => fam.testBit i
    (⟨idxs.map (fun i => (3 * m + i, (1 : Int))), some 1, big⟩ :
      Erdos1011Row)
  let equalityRows := data.map fun d =>
    (⟨(d.1, M - d.2.2.2) ::
        (d.2.2.1.map (fun j => (m + j, (1 : Int)))) ++
        [(2 * m + d.1, -M)], big, some M⟩ : Erdos1011Row)
  let minimalRows := data.map fun d =>
    (⟨((d.2.2.1.filter fun j => subSMask.testBit j).map
        (fun j => (m + j, (1 : Int)))) ++
        [(2 * m + d.1, (-1 : Int))], some 0, big⟩ : Erdos1011Row)
  dcRows ++ capRows ++ coverageRows ++ rainbowRows ++ pRows ++
    weightRow ++ tightRows ++ excessRow ++ coverRows ++ critRows ++
    equalityRows ++ minimalRows

/-- general structured 시스템의 변수 상한 목록 (모델 데이터
버전): x, z, pp, f는 1, exc는 slack. -/
def erdos1011StructuredGeneralUbData (m : Nat) (t Wprime : Nat) :
    List Nat :=
  (List.replicate (4 * m) 1) ++ List.replicate m (Wprime - t)

/-- general structured 시스템의 행 목록. -/
def erdos1011StructuredGeneralRowsWithFams (s : Nat)
    (edges : List (Nat × Nat)) (fams critFams : List Nat)
    (t S Wprime capA capB : Nat) : List Erdos1011Row :=
  erdos1011StructuredGeneralRowsData s
    (erdos1011ModelDataOfU (erdos1011IndepMasks s edges))
    (erdos1011IndepMasks s edges).length
    fams critFams t S Wprime capA capB

/-- general structured 시스템의 변수 상한 목록:
x, z, pp, f는 1, exc는 slack. -/
def erdos1011StructuredGeneralUb (s : Nat) (edges : List (Nat × Nat))
    (t Wprime : Nat) : List Nat :=
  erdos1011StructuredGeneralUbData
    (erdos1011IndepMasks s edges).length t Wprime

/-- 검증기 연결 (general): 리터럴 모델 데이터에 대한 단일 패스
Farkas 검사가 통과하면 general structured 시스템을 만족하는
배정은 없다. cert/bcert는 인덱스 오름차순이어야 한다. -/
theorem erdos1011_structuredGeneral_infeasible_of_check
    {s : Nat} {edges : List (Nat × Nat)} {fams critFams : List Nat}
    {t S Wprime capA capB : Nat}
    {U : List Nat} {data : Erdos1011ModelData} {m : Nat}
    (d : Nat) (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hU : U = erdos1011IndepMasks s edges)
    (hdata : data = erdos1011ModelDataOfU U)
    (hm : m = data.length)
    (hcheck : erdos1011FarkasCheckTree d
      (erdos1011StructuredGeneralRowsData s data m fams critFams t S
        Wprime capA capB)
      (erdos1011StructuredGeneralUbData m t Wprime)
      cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011StructuredGeneralRowsWithFams s edges fams
      critFams t S Wprime capA capB, r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredGeneralUb s edges t
        Wprime).length →
      0 ≤ x j ∧ x j ≤
        ((erdos1011StructuredGeneralUb s edges t Wprime)[j]?.getD 0 :
          Int))
    (hidx : ∀ r ∈ erdos1011StructuredGeneralRowsWithFams s edges fams
      critFams t S Wprime capA capB, ∀ p ∈ r.coeffs, p.1 < 2 ^ d) :
    False := by
  subst hU
  subst hdata
  have hm' : m = (erdos1011IndepMasks s edges).length := by
    rw [hm, erdos1011_modelDataOfU_length]
  subst hm'
  exact erdos1011_farkasTree_sound _ _ _ _ _ x hcheck hidx hrows hbounds

/-- 검증기 연결 (general, 분기 잎용). -/
theorem erdos1011_structuredGeneral_infeasible_of_check_append
    {s : Nat} {edges : List (Nat × Nat)} {fams critFams : List Nat}
    {t S Wprime capA capB : Nat}
    {U : List Nat} {data : Erdos1011ModelData} {m : Nat}
    (d : Nat) (extra : List Erdos1011Row)
    (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hU : U = erdos1011IndepMasks s edges)
    (hdata : data = erdos1011ModelDataOfU U)
    (hm : m = data.length)
    (hcheck : erdos1011FarkasCheckTree d
      (erdos1011StructuredGeneralRowsData s data m fams critFams t S
        Wprime capA capB ++ extra)
      (erdos1011StructuredGeneralUbData m t Wprime)
      cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011StructuredGeneralRowsWithFams s edges fams
      critFams t S Wprime capA capB ++ extra, r.Satisfies x)
    (hbounds : ∀ j, j < (erdos1011StructuredGeneralUb s edges t
        Wprime).length →
      0 ≤ x j ∧ x j ≤
        ((erdos1011StructuredGeneralUb s edges t Wprime)[j]?.getD 0 :
          Int))
    (hidx : ∀ r ∈ erdos1011StructuredGeneralRowsWithFams s edges fams
      critFams t S Wprime capA capB ++ extra, ∀ p ∈ r.coeffs,
      p.1 < 2 ^ d) :
    False := by
  subst hU
  subst hdata
  have hm' : m = (erdos1011IndepMasks s edges).length := by
    rw [hm, erdos1011_modelDataOfU_length]
  subst hm'
  exact erdos1011_farkasTree_sound _ _ _ _ _ x hcheck hidx hrows hbounds
