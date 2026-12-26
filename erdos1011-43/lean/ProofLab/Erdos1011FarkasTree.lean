import ProofLab.Erdos1011Farkas
import Mathlib.Tactic.Linarith

/- Erdős #1011 Farkas 검증기의 단일 패스 버전 (2026-12-20).

기존 검사기(Erdos1011FarkasCheckFast)는 행 목록을 인증서 항목마다
인덱스로 다시 찾고, 계수 함수를 변수마다 다시 평가한다. 커널
decide에서는 let으로 묶인 행 생성식이 사용처마다 다시 평가되므로
s=10 케이스(행 약 970개, 변수 약 300개) 하나에 수 분이 든다.

이 검증기는 행 목록을 한 번만 훑는다. 인증서는 행 인덱스 오름차순
이어야 하고(아니면 valid=false), 계수 합은 깊이 d 이진 트리에
쌓는다(변수 2^d개까지, 케이스마다 최소 깊이를 쓴다). 경계 인증서도 변수 상한 목록을 한 번만
훑으며 처리하므로 오름차순이어야 한다. 건전성은 기존 검사기로의
환원이 아니라 접기(fold) 불변량으로 직접 증명한다: 처리한 항목마다
계수 변화량의 x-가중합이 우변 변화량 이하이다.
-/

/-- 계수 벡터를 담는 이진 트리. leaf v는 그 부분 트리의 모든
변수 계수가 v라는 뜻이다 (처음에는 leaf 0). -/
inductive Erdos1011CoeffTree where
  | leaf (v : Int)
  | node (l r : Erdos1011CoeffTree)

/-- 깊이 d 트리에서 변수 j의 계수. 짝수 인덱스는 왼쪽, 홀수는
오른쪽으로 간다 (최하위 비트부터). -/
def erdos1011CoeffTreeGet : Nat → Erdos1011CoeffTree → Nat → Int
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => 0
  | _ + 1, .leaf v, _ => v
  | d + 1, .node l r, j =>
      if j % 2 = 0 then erdos1011CoeffTreeGet d l (j / 2)
      else erdos1011CoeffTreeGet d r (j / 2)

/-- 변수 j의 계수에 c를 더한다. -/
def erdos1011CoeffTreeUpdate : Nat → Erdos1011CoeffTree → Nat → Int →
    Erdos1011CoeffTree
  | 0, .leaf v, _, c => .leaf (v + c)
  | 0, .node _ _, _, c => .leaf c
  | d + 1, .leaf v, j, c =>
      if j % 2 = 0 then
        .node (erdos1011CoeffTreeUpdate d (.leaf v) (j / 2) c) (.leaf v)
      else
        .node (.leaf v) (erdos1011CoeffTreeUpdate d (.leaf v) (j / 2) c)
  | d + 1, .node l r, j, c =>
      if j % 2 = 0 then
        .node (erdos1011CoeffTreeUpdate d l (j / 2) c) r
      else
        .node l (erdos1011CoeffTreeUpdate d r (j / 2) c)

/-- 모든 계수가 0인가. -/
def erdos1011CoeffTreeAllZero : Nat → Erdos1011CoeffTree → Bool
  | _, .leaf v => v == 0
  | 0, .node _ _ => false
  | d + 1, .node l r =>
      erdos1011CoeffTreeAllZero d l && erdos1011CoeffTreeAllZero d r

theorem erdos1011_coeffTreeGet_leaf (d : Nat) (v : Int) (k : Nat) :
    erdos1011CoeffTreeGet d (.leaf v) k = v := by
  cases d <;> simp [erdos1011CoeffTreeGet]

theorem erdos1011_coeffTreeGet_update (d : Nat) (t : Erdos1011CoeffTree)
    (j k : Nat) (c : Int) (hj : j < 2 ^ d) (hk : k < 2 ^ d) :
    erdos1011CoeffTreeGet d (erdos1011CoeffTreeUpdate d t j c) k =
      erdos1011CoeffTreeGet d t k + (if j = k then c else 0) := by
  induction d generalizing t j k with
  | zero =>
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hj0; subst hk0
      cases t <;> simp [erdos1011CoeffTreeGet, erdos1011CoeffTreeUpdate]
  | succ d ih =>
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hj2 : j / 2 < 2 ^ d := by omega
      have hk2 : k / 2 < 2 ^ d := by omega
      by_cases hpar : j % 2 = k % 2
      · have hparj : (j % 2 = 0) = (k % 2 = 0) := by
          by_cases h : j % 2 = 0 <;> simp [h] <;> omega
        cases t with
        | leaf v =>
            by_cases h : j % 2 = 0
            · have hk' : k % 2 = 0 := by omega
              simp only [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', if_true]
              rw [ih (.leaf v) (j / 2) (k / 2) hj2 hk2]
              by_cases hjk : j = k
              · subst hjk; simp [erdos1011_coeffTreeGet_leaf]
              · have hne : j / 2 ≠ k / 2 := by
                  intro hcon; apply hjk; omega
                simp [erdos1011_coeffTreeGet_leaf, hjk, hne]
            · have hk' : ¬ k % 2 = 0 := by omega
              simp only [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', if_false]
              rw [ih (.leaf v) (j / 2) (k / 2) hj2 hk2]
              by_cases hjk : j = k
              · subst hjk; simp [erdos1011_coeffTreeGet_leaf]
              · have hne : j / 2 ≠ k / 2 := by
                  intro hcon; apply hjk; omega
                simp [erdos1011_coeffTreeGet_leaf, hjk, hne]
        | node l r =>
            by_cases h : j % 2 = 0
            · have hk' : k % 2 = 0 := by omega
              simp only [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', if_true]
              rw [ih l (j / 2) (k / 2) hj2 hk2]
              by_cases hjk : j = k
              · subst hjk; simp [erdos1011_coeffTreeGet_leaf]
              · have hne : j / 2 ≠ k / 2 := by
                  intro hcon; apply hjk; omega
                simp [erdos1011_coeffTreeGet_leaf, hjk, hne]
            · have hk' : ¬ k % 2 = 0 := by omega
              simp only [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', if_false]
              rw [ih r (j / 2) (k / 2) hj2 hk2]
              by_cases hjk : j = k
              · subst hjk; simp [erdos1011_coeffTreeGet_leaf]
              · have hne : j / 2 ≠ k / 2 := by
                  intro hcon; apply hjk; omega
                simp [erdos1011_coeffTreeGet_leaf, hjk, hne]
      · have hjk : j ≠ k := by
          intro hcon; apply hpar; rw [hcon]
        cases t with
        | leaf v =>
            by_cases h : j % 2 = 0
            · have hk' : ¬ k % 2 = 0 := by omega
              simp only [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', if_true, if_false, hjk, add_zero]
              simp [erdos1011_coeffTreeGet_leaf]
            · have hk' : k % 2 = 0 := by omega
              simp only [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', if_true, if_false, hjk, add_zero]
              simp [erdos1011_coeffTreeGet_leaf]
        | node l r =>
            by_cases h : j % 2 = 0
            · have hk' : ¬ k % 2 = 0 := by omega
              simp [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', hjk]
            · have hk' : k % 2 = 0 := by omega
              simp [erdos1011CoeffTreeUpdate, erdos1011CoeffTreeGet,
                h, hk', hjk]

theorem erdos1011_coeffTreeGet_of_allZero (d : Nat)
    (t : Erdos1011CoeffTree) (k : Nat)
    (h : erdos1011CoeffTreeAllZero d t = true) (hk : k < 2 ^ d) :
    erdos1011CoeffTreeGet d t k = 0 := by
  induction d generalizing t k with
  | zero =>
      cases t with
      | leaf v =>
          simp [erdos1011CoeffTreeAllZero, erdos1011CoeffTreeGet] at h ⊢
          exact h
      | node l r => simp [erdos1011CoeffTreeAllZero] at h
  | succ d ih =>
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hk2 : k / 2 < 2 ^ d := by omega
      cases t with
      | leaf v =>
          simp [erdos1011CoeffTreeAllZero, erdos1011CoeffTreeGet] at h ⊢
          exact h
      | node l r =>
          simp only [erdos1011CoeffTreeAllZero, Bool.and_eq_true] at h
          by_cases hpar : k % 2 = 0
          · simp only [erdos1011CoeffTreeGet, hpar, if_true]
            exact ih l (k / 2) h.1 hk2
          · simp only [erdos1011CoeffTreeGet, hpar, if_false]
            exact ih r (k / 2) h.2 hk2

/-- 희소 계수 목록에 scale을 곱해 트리에 더한다. -/
def erdos1011CoeffTreeAddCoeffs (d : Nat) (tree : Erdos1011CoeffTree)
    (coeffs : List (Nat × Int)) (scale : Int) : Erdos1011CoeffTree :=
  coeffs.foldl (fun acc p =>
    erdos1011CoeffTreeUpdate d acc p.1 (scale * p.2)) tree

theorem erdos1011_coeffTreeGet_addCoeffs (d : Nat)
    (tree : Erdos1011CoeffTree) (coeffs : List (Nat × Int)) (scale : Int)
    (k : Nat) (hk : k < 2 ^ d)
    (hcoeffs : ∀ p ∈ coeffs, p.1 < 2 ^ d) :
    erdos1011CoeffTreeGet d
        (erdos1011CoeffTreeAddCoeffs d tree coeffs scale) k =
      erdos1011CoeffTreeGet d tree k +
        scale * erdos1011Lookup coeffs k := by
  induction coeffs generalizing tree with
  | nil => simp [erdos1011CoeffTreeAddCoeffs, erdos1011Lookup]
  | cons p rest ih =>
      have hp : p.1 < 2 ^ d := hcoeffs p (by simp)
      have hrest : ∀ q ∈ rest, q.1 < 2 ^ d :=
        fun q hq => hcoeffs q (List.mem_cons_of_mem p hq)
      unfold erdos1011CoeffTreeAddCoeffs at *
      simp only [List.foldl_cons] at *
      rw [ih _ hrest]
      rw [erdos1011_coeffTreeGet_update d tree p.1 k (scale * p.2) hp hk]
      unfold erdos1011Lookup
      simp only [List.map_cons, List.sum_cons]
      by_cases hpk : p.1 = k <;> simp [hpk] <;> ring

/-- x-가중 계수합. -/
def erdos1011CoeffTreeSum (d : Nat) (tree : Erdos1011CoeffTree)
    (x : Nat → Int) : Int :=
  ∑ j ∈ Finset.range (2 ^ d), erdos1011CoeffTreeGet d tree j * x j

theorem erdos1011_coeffTreeSum_addCoeffs (d : Nat)
    (tree : Erdos1011CoeffTree) (coeffs : List (Nat × Int)) (scale : Int)
    (x : Nat → Int) (hcoeffs : ∀ p ∈ coeffs, p.1 < 2 ^ d) :
    erdos1011CoeffTreeSum d
        (erdos1011CoeffTreeAddCoeffs d tree coeffs scale) x =
      erdos1011CoeffTreeSum d tree x +
        scale * (coeffs.map fun p => p.2 * x p.1).sum := by
  unfold erdos1011CoeffTreeSum
  rw [← erdos1011_sum_lookup_mul (x := x) (n := 2 ^ d) hcoeffs]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [erdos1011_coeffTreeGet_addCoeffs d tree coeffs scale j hj hcoeffs]
  ring

theorem erdos1011_coeffTreeSum_update (d : Nat)
    (tree : Erdos1011CoeffTree) (j : Nat) (c : Int) (x : Nat → Int)
    (hj : j < 2 ^ d) :
    erdos1011CoeffTreeSum d (erdos1011CoeffTreeUpdate d tree j c) x =
      erdos1011CoeffTreeSum d tree x + c * x j := by
  unfold erdos1011CoeffTreeSum
  have hsum : (∑ k ∈ Finset.range (2 ^ d),
        (if j = k then c * x j else 0)) = c * x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hj) hmem
  rw [← hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [erdos1011_coeffTreeGet_update d tree j k c hj hk]
  by_cases hjk : j = k
  · subst hjk; simp; ring
  · simp [hjk]

/-- 한 행에 대한 인증서 항목들을 소비한다. 항목은 행 인덱스
오름차순이어야 하며, 이 행보다 앞선 인덱스가 나오면 invalid.
반환: (트리, 우변, valid, 남은 인증서). -/
def erdos1011FarkasConsumeRow (d : Nat) (row : Erdos1011Row) (idx : Nat) :
    List Erdos1011CertEntry → Erdos1011CoeffTree → Int → Bool →
    Erdos1011CoeffTree × Int × Bool × List Erdos1011CertEntry
  | [], tree, rhs, valid => (tree, rhs, valid, [])
  | e :: rest, tree, rhs, valid =>
      if e.1 == idx then
        match (if e.2.1 then row.hi else row.lo) with
        | none => erdos1011FarkasConsumeRow d row idx rest tree rhs false
        | some b =>
            erdos1011FarkasConsumeRow d row idx rest
              (erdos1011CoeffTreeAddCoeffs d tree row.coeffs
                ((e.2.2 : Int) * (if e.2.1 then 1 else -1)))
              (rhs + (e.2.2 : Int) * (if e.2.1 then b else -b)) valid
      else if e.1 < idx then (tree, rhs, false, e :: rest)
      else (tree, rhs, valid, e :: rest)

theorem erdos1011_consumeRow_valid (d : Nat) (row : Erdos1011Row)
    (idx : Nat) (cert : List Erdos1011CertEntry)
    (tree : Erdos1011CoeffTree) (rhs : Int) (valid : Bool)
    (h : (erdos1011FarkasConsumeRow d row idx cert tree rhs valid).2.2.1
      = true) :
    valid = true := by
  induction cert generalizing tree rhs valid with
  | nil => simpa [erdos1011FarkasConsumeRow] using h
  | cons e rest ih =>
      unfold erdos1011FarkasConsumeRow at h
      by_cases he : e.1 == idx
      · simp only [he, if_true] at h
        cases hb : (if e.2.1 then row.hi else row.lo) with
        | none =>
            simp only [hb] at h
            have hcontra := ih tree rhs false h
            cases hcontra
        | some b =>
            simp only [hb] at h
            exact ih _ _ _ h
      · simp only [he, Bool.false_eq_true, if_false] at h
        by_cases hlt : e.1 < idx
        · simp [hlt] at h
        · simp [hlt] at h
          exact h

theorem erdos1011_consumeRow_sound (d : Nat) (row : Erdos1011Row)
    (idx : Nat) (cert : List Erdos1011CertEntry)
    (tree : Erdos1011CoeffTree) (rhs : Int) (valid : Bool)
    (x : Nat → Int)
    (hrow : row.Satisfies x)
    (hcoeffs : ∀ p ∈ row.coeffs, p.1 < 2 ^ d)
    (hvalid : (erdos1011FarkasConsumeRow d row idx cert tree rhs
      valid).2.2.1 = true) :
    erdos1011CoeffTreeSum d
        (erdos1011FarkasConsumeRow d row idx cert tree rhs valid).1 x +
      rhs ≤
    erdos1011CoeffTreeSum d tree x +
      (erdos1011FarkasConsumeRow d row idx cert tree rhs valid).2.1 := by
  induction cert generalizing tree rhs valid with
  | nil => simp [erdos1011FarkasConsumeRow]
  | cons e rest ih =>
      unfold erdos1011FarkasConsumeRow at hvalid ⊢
      by_cases he : e.1 == idx
      · simp only [he, if_true] at hvalid ⊢
        cases hb : (if e.2.1 then row.hi else row.lo) with
        | none =>
            simp only [hb] at hvalid ⊢
            have := ih tree rhs false hvalid
            simpa using this
        | some b =>
            simp only [hb] at hvalid ⊢
            have hstep := ih
              (erdos1011CoeffTreeAddCoeffs d tree row.coeffs
                ((e.2.2 : Int) * (if e.2.1 then 1 else -1)))
              (rhs + (e.2.2 : Int) * (if e.2.1 then b else -b)) valid hvalid
            rw [erdos1011_coeffTreeSum_addCoeffs d tree row.coeffs _ x
              hcoeffs] at hstep
            have hle : ((e.2.2 : Int) * (if e.2.1 then 1 else -1)) *
                  (row.coeffs.map fun p => p.2 * x p.1).sum ≤
                (e.2.2 : Int) * (if e.2.1 then b else -b) := by
              have hmult : (0 : Int) ≤ (e.2.2 : Int) := by exact Int.natCast_nonneg _
              by_cases hside : e.2.1 = true
              · have hhi : row.hi = some b := by
                  have := hb
                  simp [hside] at this
                  exact this
                have hbound : erdos1011RowSum row x ≤ b :=
                  hrow.2 b (by rw [hhi]; exact rfl)
                simp only [hside, if_true]
                unfold erdos1011RowSum at hbound
                have := Int.mul_le_mul_of_nonneg_left hbound hmult
                calc (e.2.2 : Int) * 1 *
                      (row.coeffs.map fun p => p.2 * x p.1).sum
                    = (e.2.2 : Int) *
                      (row.coeffs.map fun p => p.2 * x p.1).sum := by ring
                  _ ≤ (e.2.2 : Int) * b := this
              · have hlo : row.lo = some b := by
                  have := hb
                  simp [hside] at this
                  exact this
                have hbound : b ≤ erdos1011RowSum row x :=
                  hrow.1 b (by rw [hlo]; exact rfl)
                simp only [hside, Bool.false_eq_true, if_false]
                unfold erdos1011RowSum at hbound
                have := Int.mul_le_mul_of_nonneg_left hbound hmult
                calc (e.2.2 : Int) * (-1) *
                      (row.coeffs.map fun p => p.2 * x p.1).sum
                    = -((e.2.2 : Int) *
                      (row.coeffs.map fun p => p.2 * x p.1).sum) := by ring
                  _ ≤ -((e.2.2 : Int) * b) := by omega
                  _ = (e.2.2 : Int) * (-b) := by ring
            omega
      · simp only [he, Bool.false_eq_true, if_false] at hvalid ⊢
        by_cases hlt : e.1 < idx
        · simp [hlt] at hvalid
        · simp [hlt]

/-- 행 목록을 한 번 훑으며 인증서를 소비한다. -/
def erdos1011FarkasFoldRows (d : Nat) :
    List Erdos1011Row → Nat → List Erdos1011CertEntry →
    Erdos1011CoeffTree → Int → Bool → Erdos1011CoeffTree × Int × Bool
  | [], _, cert, tree, rhs, valid => (tree, rhs, valid && cert.isEmpty)
  | row :: rows, idx, cert, tree, rhs, valid =>
      match erdos1011FarkasConsumeRow d row idx cert tree rhs valid with
      | (tree1, rhs1, valid1, cert1) =>
          erdos1011FarkasFoldRows d rows (idx + 1) cert1 tree1 rhs1 valid1

theorem erdos1011_foldRows_valid (d : Nat) (rows : List Erdos1011Row)
    (idx : Nat) (cert : List Erdos1011CertEntry)
    (tree : Erdos1011CoeffTree) (rhs : Int) (valid : Bool)
    (h : (erdos1011FarkasFoldRows d rows idx cert tree rhs valid).2.2
      = true) :
    valid = true := by
  induction rows generalizing idx cert tree rhs valid with
  | nil =>
      simp [erdos1011FarkasFoldRows] at h
      exact h.1
  | cons row rows ih =>
      unfold erdos1011FarkasFoldRows at h
      cases hc : erdos1011FarkasConsumeRow d row idx cert tree rhs valid
        with
      | mk tree1 rest1 =>
          cases rest1 with
          | mk rhs1 rest2 =>
              cases rest2 with
              | mk valid1 cert1 =>
                  simp only [hc] at h
                  have hv1 : valid1 = true := ih _ _ _ _ _ h
                  have : (erdos1011FarkasConsumeRow d row idx cert tree rhs
                      valid).2.2.1 = true := by rw [hc]; exact hv1
                  exact erdos1011_consumeRow_valid d row idx cert tree rhs
                    valid this

theorem erdos1011_foldRows_sound (d : Nat) (rows : List Erdos1011Row)
    (idx : Nat) (cert : List Erdos1011CertEntry)
    (tree : Erdos1011CoeffTree) (rhs : Int) (valid : Bool)
    (x : Nat → Int)
    (hrows : ∀ r ∈ rows, r.Satisfies x ∧
      ∀ p ∈ r.coeffs, p.1 < 2 ^ d)
    (hvalid : (erdos1011FarkasFoldRows d rows idx cert tree rhs
      valid).2.2 = true) :
    erdos1011CoeffTreeSum d
        (erdos1011FarkasFoldRows d rows idx cert tree rhs valid).1 x +
      rhs ≤
    erdos1011CoeffTreeSum d tree x +
      (erdos1011FarkasFoldRows d rows idx cert tree rhs valid).2.1 := by
  induction rows generalizing idx cert tree rhs valid with
  | nil => simp [erdos1011FarkasFoldRows]
  | cons row rows ih =>
      have hrow := hrows row (by simp)
      have hrest : ∀ r ∈ rows, r.Satisfies x ∧
          ∀ p ∈ r.coeffs, p.1 < 2 ^ d :=
        fun r hr => hrows r (List.mem_cons_of_mem row hr)
      unfold erdos1011FarkasFoldRows at hvalid ⊢
      cases hc : erdos1011FarkasConsumeRow d row idx cert tree rhs valid
        with
      | mk tree1 rest1 =>
          cases rest1 with
          | mk rhs1 rest2 =>
              cases rest2 with
              | mk valid1 cert1 =>
                  simp only [hc] at hvalid ⊢
                  have hv1 : valid1 = true :=
                    erdos1011_foldRows_valid d rows (idx + 1) cert1 tree1
                      rhs1 valid1 hvalid
                  have hconsume_valid :
                      (erdos1011FarkasConsumeRow d row idx cert tree rhs
                        valid).2.2.1 = true := by rw [hc]; exact hv1
                  have h1 := erdos1011_consumeRow_sound d row idx cert tree
                    rhs valid x hrow.1 hrow.2 hconsume_valid
                  rw [hc] at h1
                  simp only at h1
                  have h2 := ih (idx + 1) cert1 tree1 rhs1 valid1 hrest
                    hvalid
                  omega

/-- 한 변수에 대한 경계 인증서 항목들을 소비한다. -/
def erdos1011FarkasConsumeUb (d : Nat) (u : Nat) (idx : Nat) :
    List Erdos1011BoundEntry → Erdos1011CoeffTree → Int → Bool →
    Erdos1011CoeffTree × Int × Bool × List Erdos1011BoundEntry
  | [], tree, rhs, valid => (tree, rhs, valid, [])
  | e :: rest, tree, rhs, valid =>
      if e.1 == idx then
        erdos1011FarkasConsumeUb d u idx rest
          (erdos1011CoeffTreeUpdate d tree idx
            (if e.2.1 then (e.2.2 : Int) else -(e.2.2 : Int)))
          (rhs + (if e.2.1 then (e.2.2 : Int) * (u : Int) else 0)) valid
      else if e.1 < idx then (tree, rhs, false, e :: rest)
      else (tree, rhs, valid, e :: rest)

theorem erdos1011_consumeUb_valid (d : Nat) (u idx : Nat)
    (bcert : List Erdos1011BoundEntry) (tree : Erdos1011CoeffTree)
    (rhs : Int) (valid : Bool)
    (h : (erdos1011FarkasConsumeUb d u idx bcert tree rhs valid).2.2.1
      = true) :
    valid = true := by
  induction bcert generalizing tree rhs valid with
  | nil => simpa [erdos1011FarkasConsumeUb] using h
  | cons e rest ih =>
      unfold erdos1011FarkasConsumeUb at h
      by_cases he : e.1 == idx
      · simp only [he, if_true] at h
        exact ih _ _ _ h
      · simp only [he, Bool.false_eq_true, if_false] at h
        by_cases hlt : e.1 < idx
        · simp [hlt] at h
        · simp [hlt] at h
          exact h

theorem erdos1011_consumeUb_sound (d : Nat) (u idx : Nat)
    (bcert : List Erdos1011BoundEntry) (tree : Erdos1011CoeffTree)
    (rhs : Int) (valid : Bool) (x : Nat → Int)
    (hidx : idx < 2 ^ d)
    (hbound : 0 ≤ x idx ∧ x idx ≤ (u : Int))
    (hvalid : (erdos1011FarkasConsumeUb d u idx bcert tree rhs
      valid).2.2.1 = true) :
    erdos1011CoeffTreeSum d
        (erdos1011FarkasConsumeUb d u idx bcert tree rhs valid).1 x +
      rhs ≤
    erdos1011CoeffTreeSum d tree x +
      (erdos1011FarkasConsumeUb d u idx bcert tree rhs valid).2.1 := by
  induction bcert generalizing tree rhs valid with
  | nil => simp [erdos1011FarkasConsumeUb]
  | cons e rest ih =>
      unfold erdos1011FarkasConsumeUb at hvalid ⊢
      by_cases he : e.1 == idx
      · simp only [he, if_true] at hvalid ⊢
        have hstep := ih
          (erdos1011CoeffTreeUpdate d tree idx
            (if e.2.1 then (e.2.2 : Int) else -(e.2.2 : Int)))
          (rhs + (if e.2.1 then (e.2.2 : Int) * (u : Int) else 0)) valid
          hvalid
        rw [erdos1011_coeffTreeSum_update d tree idx _ x hidx] at hstep
        have hle : (if e.2.1 then (e.2.2 : Int) else -(e.2.2 : Int)) *
              x idx ≤
            (if e.2.1 then (e.2.2 : Int) * (u : Int) else 0) := by
          have hmult : (0 : Int) ≤ (e.2.2 : Int) := by exact Int.natCast_nonneg _
          by_cases hside : e.2.1 = true
          · simp only [hside, if_true]
            exact Int.mul_le_mul_of_nonneg_left hbound.2 hmult
          · simp only [hside, Bool.false_eq_true, if_false]
            have : (0 : Int) ≤ (e.2.2 : Int) * x idx :=
              Int.mul_nonneg hmult hbound.1
            linarith
        omega
      · simp only [he, Bool.false_eq_true, if_false] at hvalid ⊢
        by_cases hlt : e.1 < idx
        · simp [hlt] at hvalid
        · simp [hlt]

/-- 변수 상한 목록을 한 번 훑으며 경계 인증서를 소비한다. -/
def erdos1011FarkasFoldUb (d : Nat) :
    List Nat → Nat → List Erdos1011BoundEntry →
    Erdos1011CoeffTree → Int → Bool → Erdos1011CoeffTree × Int × Bool
  | [], _, bcert, tree, rhs, valid => (tree, rhs, valid && bcert.isEmpty)
  | u :: rest, idx, bcert, tree, rhs, valid =>
      match erdos1011FarkasConsumeUb d u idx bcert tree rhs valid with
      | (tree1, rhs1, valid1, bcert1) =>
          erdos1011FarkasFoldUb d rest (idx + 1) bcert1 tree1 rhs1 valid1

theorem erdos1011_foldUb_valid (d : Nat) (ub : List Nat) (idx : Nat)
    (bcert : List Erdos1011BoundEntry) (tree : Erdos1011CoeffTree)
    (rhs : Int) (valid : Bool)
    (h : (erdos1011FarkasFoldUb d ub idx bcert tree rhs valid).2.2
      = true) :
    valid = true := by
  induction ub generalizing idx bcert tree rhs valid with
  | nil =>
      simp [erdos1011FarkasFoldUb] at h
      exact h.1
  | cons u rest ih =>
      unfold erdos1011FarkasFoldUb at h
      cases hc : erdos1011FarkasConsumeUb d u idx bcert tree rhs valid
        with
      | mk tree1 rest1 =>
          cases rest1 with
          | mk rhs1 rest2 =>
              cases rest2 with
              | mk valid1 bcert1 =>
                  simp only [hc] at h
                  have hv1 : valid1 = true := ih _ _ _ _ _ h
                  have : (erdos1011FarkasConsumeUb d u idx bcert tree rhs
                      valid).2.2.1 = true := by rw [hc]; exact hv1
                  exact erdos1011_consumeUb_valid d u idx bcert tree rhs
                    valid this

theorem erdos1011_foldUb_sound (d : Nat) (ub : List Nat) (idx : Nat)
    (bcert : List Erdos1011BoundEntry) (tree : Erdos1011CoeffTree)
    (rhs : Int) (valid : Bool) (x : Nat → Int)
    (hlen : idx + ub.length ≤ 2 ^ d)
    (hbound : ∀ k, k < ub.length →
      0 ≤ x (idx + k) ∧ x (idx + k) ≤ (ub[k]?.getD 0 : Int))
    (hvalid : (erdos1011FarkasFoldUb d ub idx bcert tree rhs
      valid).2.2 = true) :
    erdos1011CoeffTreeSum d
        (erdos1011FarkasFoldUb d ub idx bcert tree rhs valid).1 x +
      rhs ≤
    erdos1011CoeffTreeSum d tree x +
      (erdos1011FarkasFoldUb d ub idx bcert tree rhs valid).2.1 := by
  induction ub generalizing idx bcert tree rhs valid with
  | nil => simp [erdos1011FarkasFoldUb]
  | cons u rest ih =>
      have hidx : idx < 2 ^ d := by
        simp at hlen
        omega
      have hbound0 : 0 ≤ x idx ∧ x idx ≤ (u : Int) := by
        have h := hbound 0 (by simp)
        simpa using h
      have hbound_rest : ∀ k, k < rest.length →
          0 ≤ x (idx + 1 + k) ∧ x (idx + 1 + k) ≤ (rest[k]?.getD 0 : Int) := by
        intro k hk
        have h := hbound (k + 1) (by simp; omega)
        have heq : idx + (k + 1) = idx + 1 + k := by omega
        rw [heq] at h
        have hget : (u :: rest)[k + 1]?.getD 0 = rest[k]?.getD 0 := by
          simp [List.getElem?_cons_succ]
        rw [hget] at h
        exact h
      have hlen_rest : idx + 1 + rest.length ≤ 2 ^ d := by
        simp at hlen ⊢
        omega
      unfold erdos1011FarkasFoldUb at hvalid ⊢
      cases hc : erdos1011FarkasConsumeUb d u idx bcert tree rhs valid
        with
      | mk tree1 rest1 =>
          cases rest1 with
          | mk rhs1 rest2 =>
              cases rest2 with
              | mk valid1 bcert1 =>
                  simp only [hc] at hvalid ⊢
                  have hv1 : valid1 = true :=
                    erdos1011_foldUb_valid d rest (idx + 1) bcert1 tree1
                      rhs1 valid1 hvalid
                  have hconsume_valid :
                      (erdos1011FarkasConsumeUb d u idx bcert tree rhs
                        valid).2.2.1 = true := by rw [hc]; exact hv1
                  have h1 := erdos1011_consumeUb_sound d u idx bcert tree
                    rhs valid x hidx hbound0 hconsume_valid
                  rw [hc] at h1
                  simp only at h1
                  have h2 := ih (idx + 1) bcert1 tree1 rhs1 valid1
                    hlen_rest hbound_rest hvalid
                  omega

/-- 단일 패스 Farkas 검증기. cert는 행 인덱스 오름차순, bcert는
변수 인덱스 오름차순이어야 한다. 변수와 계수 인덱스는 2^d 미만
이어야 한다. -/
def erdos1011FarkasCheckTree (d : Nat) (rows : List Erdos1011Row)
    (ub : List Nat) (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry) : Bool :=
  match erdos1011FarkasFoldRows d rows 0 cert (.leaf 0) 0 true with
  | (tree1, rhs1, valid1) =>
      match erdos1011FarkasFoldUb d ub 0 bcert tree1 rhs1 valid1 with
      | (tree2, rhs2, valid2) =>
          valid2 && erdos1011CoeffTreeAllZero d tree2 &&
            decide (rhs2 < 0) && decide (ub.length ≤ 2 ^ d)

/-- 단일 패스 검증기 건전성: 검사를 통과하면 시스템을 만족하는
배정은 없다. -/
theorem erdos1011_farkasTree_sound (d : Nat) (rows : List Erdos1011Row)
    (ub : List Nat) (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry) (x : Nat → Int)
    (hcheck : erdos1011FarkasCheckTree d rows ub cert bcert = true)
    (hidx : ∀ r ∈ rows, ∀ p ∈ r.coeffs, p.1 < 2 ^ d)
    (hrows : ∀ r ∈ rows, r.Satisfies x)
    (hbounds : ∀ j, j < ub.length →
      0 ≤ x j ∧ x j ≤ (ub[j]?.getD 0 : Int)) :
    False := by
  unfold erdos1011FarkasCheckTree at hcheck
  cases hfr : erdos1011FarkasFoldRows d rows 0 cert (.leaf 0) 0 true with
  | mk tree1 rest1 =>
      cases rest1 with
      | mk rhs1 valid1 =>
          cases hfu : erdos1011FarkasFoldUb d ub 0 bcert tree1 rhs1
              valid1 with
          | mk tree2 rest2 =>
              cases rest2 with
              | mk rhs2 valid2 =>
                  simp only [hfr, hfu, Bool.and_eq_true, decide_eq_true_eq]
                    at hcheck
                  obtain ⟨⟨⟨hvalid2, hallzero⟩, hrhs2⟩, hublen⟩ := hcheck
                  have h1 := erdos1011_foldRows_sound d rows 0 cert
                    (.leaf 0) 0 true x
                    (fun r hr => ⟨hrows r hr, fun p hp =>
                      hidx r hr p hp⟩)
                    (by
                      have hv : valid1 = true :=
                        erdos1011_foldUb_valid d ub 0 bcert tree1 rhs1
                          valid1 (by rw [hfu]; exact hvalid2)
                      rw [hfr]
                      exact hv)
                  rw [hfr] at h1
                  simp only at h1
                  have h2 := erdos1011_foldUb_sound d ub 0 bcert tree1
                    rhs1 valid1 x (by omega)
                    (fun k hk => by simpa using hbounds k hk)
                    (by rw [hfu]; exact hvalid2)
                  rw [hfu] at h2
                  simp only at h2
                  have hsum0 : erdos1011CoeffTreeSum d (.leaf 0) x = 0 := by
                    unfold erdos1011CoeffTreeSum
                    apply Finset.sum_eq_zero
                    intro j _
                    rw [erdos1011_coeffTreeGet_leaf]
                    simp
                  have hsum2 : erdos1011CoeffTreeSum d tree2 x = 0 := by
                    unfold erdos1011CoeffTreeSum
                    apply Finset.sum_eq_zero
                    intro j hj
                    rw [Finset.mem_range] at hj
                    have : erdos1011CoeffTreeGet d tree2 j = 0 :=
                      erdos1011_coeffTreeGet_of_allZero d tree2 j
                        hallzero hj
                    rw [this]
                    simp
                  omega
