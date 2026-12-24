import ProofLab.Erdos1011Pricing8Models

/- s=8 접합: 모델 인코딩 `erdos1011ModelU8 e`와
`erdos1011Valid8 e`의 의미 동등성.

- 유효 모델에서는 `erdos1011ModelU8 e`가 C5+추가 간선
  그래프의 비어 있지 않은 독립집합족과 같다.
- `erdos1011Valid8 e`는 추가 간선이 6개이고 그 그래프에
  삼각형이 없는 것과 동등하다.
검사는 e<2^18 전체를 배치로 나눠 decide +kernel로 한다.
추가 간선 수가 6개가 아닌 e는 가볍게 건너뛴다.
-/

/-- 정점 삼중 56개. -/
def erdos1011Triples8 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,1,7), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,2,7),
   (0,3,4), (0,3,5), (0,3,6), (0,3,7), (0,4,5), (0,4,6), (0,4,7), (0,5,6), (0,5,7), (0,6,7), (1,2,3),
   (1,2,4), (1,2,5), (1,2,6), (1,2,7), (1,3,4), (1,3,5), (1,3,6), (1,3,7), (1,4,5), (1,4,6), (1,4,7),
   (1,5,6), (1,5,7), (1,6,7), (2,3,4), (2,3,5), (2,3,6), (2,3,7), (2,4,5), (2,4,6), (2,4,7), (2,5,6),
   (2,5,7), (2,6,7), (3,4,5), (3,4,6), (3,4,7), (3,5,6), (3,5,7), (3,6,7), (4,5,6), (4,5,7), (4,6,7),
   (5,6,7)]

/-- C5 인접 표: 비트 u*8+v가 인접 여부이다. -/
def erdos1011AdjTable8 : Nat := 38990906642

/-- 추가 간선 (u, v)의 마스크 비트. 후보 목록
`erdos1011Possible8` 순서와 맞춘다 (u<v인 경우). -/
def erdos1011EdgeBit8 (u v : Nat) : Nat :=
  if u < 5 && 5 ≤ v then 2 ^ (u * 3 + (v - 5))
  else if 5 ≤ u && 5 ≤ v then
    if u == 5 then 2 ^ (15 + (v - 6)) else 2 ^ 17
  else 0

/-- e가 나타내는 추가 간선 목록. -/
def erdos1011ExtraEdges8 (e : Nat) : List (Nat × Nat) :=
  (List.range 18).filterMap fun k =>
    if e.testBit k then erdos1011Possible8[k]? else none

/-- C5+추가 간선 그래프의 인접 판정 (u ≠ v인 경우). -/
def erdos1011Adj8 (e u v : Nat) : Bool :=
  ((erdos1011AdjTable8 >>> (u * 8 + v)) &&& 1) == 1 ||
    (e &&& erdos1011EdgeBit8 (min u v) (max u v)) != 0

/-- 추가 간선 수 (18비트 마스크의 popcount). -/
def erdos1011Popcount8 (e : Nat) : Nat :=
  erdos1011Weight16 (e &&& 65535) + erdos1011Weight16 (e >>> 16)

/-- 삼각형 없음 판정. -/
def erdos1011TriangleFree8 (e : Nat) : Bool :=
  erdos1011Triples8.all fun t =>
    !(erdos1011Adj8 e t.1 t.2.1 &&
      erdos1011Adj8 e t.2.1 t.2.2 &&
      erdos1011Adj8 e t.1 t.2.2)

/-- e 구간 접합 검사. -/
def erdos1011Check8JunctionRange (lo count : Nat) : Bool :=
  (List.range count).all fun k =>
    let e := lo + k
    (erdos1011Popcount8 e != 6 ||
      erdos1011Valid8 e == erdos1011TriangleFree8 e) &&
    (!erdos1011Valid8 e ||
      decide (erdos1011ModelU8 e =
        erdos1011IndepMasks 8
          (erdos1011Edges8Univ ++ erdos1011ExtraEdges8 e)))
