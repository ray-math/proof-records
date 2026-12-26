import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Erdős #1011 structured MILP 인증서의 Lean 이전: Farkas 인증서 검증기.

배경 (notes/erdos1011.md, 2026-12-20): n=41의 structured MILP 케이스
344개는 전부 LP 완화부터 infeasible이고, n=40 표본(s8 ℓ5 갈래
898개)도 872개가 LP infeasible, 나머지 26개는 변수 분기 후 잎에서
LP infeasible이다 (분기 트리 예: 111노드/56잎). 따라서 HiGHS의
infeasibility 판정을 그대로 믿지 않고, 쌍대 승수(Farkas 인증서)를
받아 Lean 안에서 `decide +kernel`로 검증하는 방식으로 이전한다.
인증서는 작다: n=41 케이스 예에서 승수 지지집합 30개, 유리수
분모·분자 모두 두 자리 이하. 공통분모로 스케일하면 정수 승수가 된다.

형식: 시스템은 행 목록이다. 각 행은 희소 계수 목록과 하한·상한
(Option Int)이다. 변수 x_j는 0 ≤ x_j ≤ ub_j를 만족한다고 가정한다
(실제 용도는 지시변수 0/1과 초과변수). 인증서는 행의 한쪽 부등식
(상한 쪽: Σ c x ≤ hi, 하한 쪽: -Σ c x ≤ -lo)과 변수 경계
(-x_j ≤ 0, x_j ≤ ub_j)에 음이 아닌 정수 승수를 붙인 목록이다.
검증기는 승수 가중합에서 각 변수 계수가 0이 되고 우변 합이
음수가 되는지 검사한다. 그러면 시스템을 만족하는 배정은 없다.

이 파일은 검증기와 건전성 정리까지만 담는다. structured 시스템
자체(DegreeCompatible·coverage·rainbow 등호 구조)를 잔여 그래프
모델에서 생성하는 정의와, 반례 족 (A,B,P)에서 배정을 만드는
접합은 별도 파일의 일이다 (notes의 빠진 연결 목록 참조).
-/

/-- 선형 시스템의 행: 희소 계수 목록, 하한, 상한. -/
structure Erdos1011Row where
  coeffs : List (Nat × Int)
  lo : Option Int
  hi : Option Int
deriving DecidableEq

/-- 행의 좌변 값. -/
def erdos1011RowSum (r : Erdos1011Row) (x : Nat → Int) : Int :=
  (r.coeffs.map fun p => p.2 * x p.1).sum

/-- 배정이 행을 만족한다. -/
def Erdos1011Row.Satisfies (r : Erdos1011Row) (x : Nat → Int) : Prop :=
  (∀ b ∈ r.lo, b ≤ erdos1011RowSum r x) ∧
  (∀ b ∈ r.hi, erdos1011RowSum r x ≤ b)

/-- 인증서 항목: (행 인덱스, 상한 쪽인가, 승수).
상한 쪽은 Σ c x ≤ hi, 하한 쪽은 -Σ c x ≤ -lo 를 쓴다. -/
abbrev Erdos1011CertEntry := Nat × Bool × Nat

/-- 경계 인증서 항목: (변수 인덱스, 상한 쪽인가, 승수).
상한 쪽은 x_j ≤ ub_j, 하한 쪽은 -x_j ≤ 0 을 쓴다. -/
abbrev Erdos1011BoundEntry := Nat × Bool × Nat

/-- 희소 계수 목록에서 변수 j의 계수 합 (중복 인덱스 허용). -/
def erdos1011Lookup (coeffs : List (Nat × Int)) (j : Nat) : Int :=
  (coeffs.map fun p => if p.1 = j then p.2 else 0).sum

/-- 인증서 가중합에서 변수 j의 총계수. 행 인덱스가 범위를 벗어나면
0으로 취급하지만, 검증기가 그런 항목을 따로 거부한다. -/
def erdos1011CertCoeff (rows : List Erdos1011Row)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry)
    (j : Nat) : Int :=
  (cert.map fun e =>
    match rows[e.1]? with
    | none => 0
    | some r => (e.2.2 : Int) *
        (if e.2.1 then erdos1011Lookup r.coeffs j
         else -erdos1011Lookup r.coeffs j)).sum +
  (bcert.map fun e =>
    if e.1 = j then (if e.2.1 then (e.2.2 : Int) else -(e.2.2 : Int))
    else 0).sum

/-- 인증서 가중합의 우변. 경계가 없는 쪽을 쓰면 검증기가 거부한다. -/
def erdos1011CertRhs (rows : List Erdos1011Row) (ub : List Nat)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry) :
    Int :=
  (cert.map fun e =>
    match rows[e.1]? with
    | none => 0
    | some r =>
      match (if e.2.1 then r.hi else r.lo) with
      | none => 0
      | some b => (e.2.2 : Int) * (if e.2.1 then b else -b)).sum +
  (bcert.map fun e =>
    if e.2.1 then (e.2.2 : Int) * (ub[e.1]?.getD 0 : Int) else 0).sum

/-- 인증서 항목이 실제로 존재하는 부등식을 가리키는가. -/
def erdos1011CertValid (rows : List Erdos1011Row) (ub : List Nat)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry) :
    Bool :=
  cert.all (fun e =>
    match rows[e.1]? with
    | none => false
    | some r => (if e.2.1 then r.hi else r.lo).isSome) &&
  bcert.all (fun e => e.1 < ub.length)

/-- Farkas 검증기: 모든 변수 계수가 0이고 우변이 음수이면
시스템은 infeasible이다. 변수 개수는 ub의 길이로 정한다.
행 계수 인덱스가 변수 범위 안에 있는지는 호출 쪽이 보장해야 하며,
건전성 정리의 가정에 들어간다. -/
def erdos1011FarkasCheck (rows : List Erdos1011Row) (ub : List Nat)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry) :
    Bool :=
  erdos1011CertValid rows ub cert bcert &&
  (List.range ub.length).all
    (fun j => erdos1011CertCoeff rows cert bcert j == 0) &&
  decide (erdos1011CertRhs rows ub cert bcert < 0)

/- 건전성 증명. 핵심 항등식: 인증서 가중합의 좌변은
Σ_j (총계수_j) * x_j 와 같고, 각 항은 승수 × 우변 이하이다. -/

theorem erdos1011_sum_lookup_mul {coeffs : List (Nat × Int)}
    {x : Nat → Int} {n : Nat}
    (h : ∀ p ∈ coeffs, p.1 < n) :
    (∑ j ∈ Finset.range n, erdos1011Lookup coeffs j * x j) =
      (coeffs.map fun p => p.2 * x p.1).sum := by
  induction coeffs with
  | nil => simp [erdos1011Lookup]
  | cons p rest ih =>
    have hp : p.1 < n := h p (by simp)
    have hrest : ∀ q ∈ rest, q.1 < n :=
      fun q hq => h q (List.mem_cons_of_mem p hq)
    have hlookup : ∀ j, erdos1011Lookup (p :: rest) j =
        (if p.1 = j then p.2 else 0) + erdos1011Lookup rest j := by
      intro j
      simp [erdos1011Lookup]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hlookup j, add_mul]),
      Finset.sum_add_distrib, ih hrest]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hp) hmem

theorem erdos1011_list_sum_mul {α : Type} (l : List α) (f : α → Int)
    (c : Int) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem erdos1011_list_sum_add {α : Type} (l : List α)
    (f g : α → Int) :
    (l.map fun a => f a + g a).sum =
      (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- 행 인증서 부분의 항등식 (cert에 대한 귀납). -/
theorem erdos1011_cert_rows_lhs (rows : List Erdos1011Row) (ub : List Nat)
    (cert : List Erdos1011CertEntry) (x : Nat → Int)
    (hrows : ∀ r ∈ rows, ∀ p ∈ r.coeffs, p.1 < ub.length) :
    (∑ j ∈ Finset.range ub.length,
        (cert.map fun e =>
          match rows[e.1]? with
          | none => (0 : Int)
          | some r => (e.2.2 : Int) *
              (if e.2.1 then erdos1011Lookup r.coeffs j
               else -erdos1011Lookup r.coeffs j)).sum * x j) =
      (cert.map fun e =>
        match rows[e.1]? with
        | none => (0 : Int)
        | some r => (e.2.2 : Int) *
            (if e.2.1 then erdos1011RowSum r x
             else -erdos1011RowSum r x)).sum := by
  induction cert with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_congr rfl (fun j _ => add_mul _ _ _),
      Finset.sum_add_distrib, ih]
    congr 1
    cases hr : rows[e.1]? with
    | none => simp
    | some r =>
      have hr_mem : r ∈ rows := by
        obtain ⟨h, hh⟩ := List.getElem?_eq_some_iff.mp hr
        rw [← hh]
        exact List.getElem_mem h
      have hsum := erdos1011_sum_lookup_mul (x := x) (n := ub.length)
        (hrows r hr_mem)
      rw [Finset.sum_congr rfl (fun j _ =>
        show (e.2.2 : Int) *
            (if e.2.1 then erdos1011Lookup r.coeffs j
             else -erdos1011Lookup r.coeffs j) * x j =
          (e.2.2 : Int) *
            ((if e.2.1 then erdos1011Lookup r.coeffs j
              else -erdos1011Lookup r.coeffs j) * x j) by ring),
        ← Finset.mul_sum]
      congr 1
      by_cases hup : e.2.1 = true
      · simp only [hup, if_true]
        exact hsum
      · simp only [hup, Bool.false_eq_true, if_false]
        rw [Finset.sum_congr rfl (fun j _ =>
          show -erdos1011Lookup r.coeffs j * x j =
            -(erdos1011Lookup r.coeffs j * x j) by ring),
          Finset.sum_neg_distrib, hsum]
        rfl

/-- 경계 인증서 부분의 항등식 (bcert에 대한 귀납). -/
theorem erdos1011_cert_bounds_lhs (ub : List Nat)
    (bcert : List Erdos1011BoundEntry) (x : Nat → Int)
    (hbcert : ∀ e ∈ bcert, e.1 < ub.length) :
    (∑ j ∈ Finset.range ub.length,
        (bcert.map fun e =>
          if e.1 = j then (if e.2.1 then (e.2.2 : Int) else -(e.2.2 : Int))
          else 0).sum * x j) =
      (bcert.map fun e =>
        if e.2.1 then (e.2.2 : Int) * x e.1
        else -(e.2.2 : Int) * x e.1).sum := by
  induction bcert with
  | nil => simp
  | cons e rest ih =>
    have he : e.1 < ub.length := hbcert e (by simp)
    have hrest : ∀ f ∈ rest, f.1 < ub.length :=
      fun f hf => hbcert f (List.mem_cons_of_mem e hf)
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_congr rfl (fun j _ => add_mul _ _ _),
      Finset.sum_add_distrib, ih hrest]
    congr 1
    rw [Finset.sum_eq_single e.1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_range.mpr he) hmem

/-- 인증서 가중합 좌변의 두 표현이 같다. -/
theorem erdos1011_cert_lhs_eq (rows : List Erdos1011Row) (ub : List Nat)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry)
    (x : Nat → Int)
    (hrows : ∀ r ∈ rows, ∀ p ∈ r.coeffs, p.1 < ub.length)
    (hbcert : ∀ e ∈ bcert, e.1 < ub.length) :
    (∑ j ∈ Finset.range ub.length,
        erdos1011CertCoeff rows cert bcert j * x j) =
      (cert.map fun e =>
        match rows[e.1]? with
        | none => (0 : Int)
        | some r => (e.2.2 : Int) *
            (if e.2.1 then erdos1011RowSum r x
             else -erdos1011RowSum r x)).sum +
      (bcert.map fun e =>
        if e.2.1 then (e.2.2 : Int) * x e.1
        else -(e.2.2 : Int) * x e.1).sum := by
  unfold erdos1011CertCoeff
  rw [Finset.sum_congr rfl (fun j _ => add_mul _ _ _),
    Finset.sum_add_distrib,
    erdos1011_cert_rows_lhs rows ub cert x hrows,
    erdos1011_cert_bounds_lhs ub bcert x hbcert]

theorem erdos1011_list_sum_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

/-- Farkas 검증기 건전성: 검사를 통과하면 시스템을 만족하는
배정은 없다. 배정은 모든 행과 0 ≤ x_j ≤ ub_j를 만족해야 한다. -/
theorem erdos1011_farkas_sound (rows : List Erdos1011Row) (ub : List Nat)
    (cert : List Erdos1011CertEntry) (bcert : List Erdos1011BoundEntry)
    (x : Nat → Int)
    (hcheck : erdos1011FarkasCheck rows ub cert bcert = true)
    (hrows_idx : ∀ r ∈ rows, ∀ p ∈ r.coeffs, p.1 < ub.length)
    (hrows : ∀ r ∈ rows, r.Satisfies x)
    (hbounds : ∀ j, j < ub.length →
      0 ≤ x j ∧ x j ≤ (ub[j]?.getD 0 : Int)) :
    False := by
  unfold erdos1011FarkasCheck at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hvalid, hcoeff⟩, hrhs⟩ := hcheck
  have hrhs' : erdos1011CertRhs rows ub cert bcert < 0 :=
    of_decide_eq_true hrhs
  unfold erdos1011CertValid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  obtain ⟨hcert_valid, hbcert_valid⟩ := hvalid
  have hbcert_lt : ∀ e ∈ bcert, e.1 < ub.length := by
    intro e he
    have h := (List.all_eq_true.mp hbcert_valid) e he
    exact of_decide_eq_true h
  have hcoeff_zero : ∀ j, j < ub.length →
      erdos1011CertCoeff rows cert bcert j = 0 := by
    intro j hj
    have h := (List.all_eq_true.mp hcoeff) j (List.mem_range.mpr hj)
    exact beq_iff_eq.mp h
  have hlhs_zero :
      (∑ j ∈ Finset.range ub.length,
        erdos1011CertCoeff rows cert bcert j * x j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hcoeff_zero j (Finset.mem_range.mp hj)]
    simp
  rw [erdos1011_cert_lhs_eq rows ub cert bcert x hrows_idx hbcert_lt]
    at hlhs_zero
  -- 각 항이 우변 항 이하이다
  have hcert_le :
      (cert.map fun e =>
        match rows[e.1]? with
        | none => (0 : Int)
        | some r => (e.2.2 : Int) *
            (if e.2.1 then erdos1011RowSum r x
             else -erdos1011RowSum r x)).sum ≤
      (cert.map fun e =>
        match rows[e.1]? with
        | none => (0 : Int)
        | some r =>
          match (if e.2.1 then r.hi else r.lo) with
          | none => (0 : Int)
          | some b => (e.2.2 : Int) * (if e.2.1 then b else -b)).sum := by
    apply erdos1011_list_sum_le
    intro e he
    have hval := (List.all_eq_true.mp hcert_valid) e he
    cases hr : rows[e.1]? with
    | none => simp [hr] at hval
    | some r =>
      have hr_mem : r ∈ rows := by
        obtain ⟨h, hh⟩ := List.getElem?_eq_some_iff.mp hr
        rw [← hh]
        exact List.getElem_mem h
      have hsat := hrows r hr_mem
      have hc : (0 : Int) ≤ e.2.2 := by exact_mod_cast Nat.zero_le _
      by_cases hup : e.2.1 = true
      · simp only [hr, hup, if_true] at hval ⊢
        cases hhi : r.hi with
        | none => simp [hhi] at hval
        | some b =>
          simp only [hhi]
          exact Int.mul_le_mul_of_nonneg_left
            (hsat.2 b (by rw [hhi]; exact rfl)) hc
      · simp only [hr, hup, Bool.false_eq_true, if_false] at hval ⊢
        cases hlo : r.lo with
        | none => simp [hlo] at hval
        | some b =>
          simp only [hlo]
          have hle : b ≤ erdos1011RowSum r x :=
            hsat.1 b (by rw [hlo]; exact rfl)
          have : -erdos1011RowSum r x ≤ -b := by omega
          exact Int.mul_le_mul_of_nonneg_left this hc
  have hbcert_le :
      (bcert.map fun e =>
        if e.2.1 then (e.2.2 : Int) * x e.1
        else -(e.2.2 : Int) * x e.1).sum ≤
      (bcert.map fun e =>
        if e.2.1 then (e.2.2 : Int) * (ub[e.1]?.getD 0 : Int)
        else 0).sum := by
    apply erdos1011_list_sum_le
    intro e he
    have hc : (0 : Int) ≤ e.2.2 := by exact_mod_cast Nat.zero_le _
    obtain ⟨h0, hub⟩ := hbounds e.1 (hbcert_lt e he)
    by_cases hup : e.2.1 = true
    · simp only [hup, if_true]
      exact Int.mul_le_mul_of_nonneg_left hub hc
    · simp only [hup, Bool.false_eq_true, if_false]
      have hnonneg : (0 : Int) ≤ (e.2.2 : Int) * x e.1 :=
        Int.mul_nonneg hc h0
      rw [neg_mul]
      omega
  have hrhs2 :
      (cert.map fun e =>
        match rows[e.1]? with
        | none => (0 : Int)
        | some r =>
          match (if e.2.1 then r.hi else r.lo) with
          | none => (0 : Int)
          | some b => (e.2.2 : Int) * (if e.2.1 then b else -b)).sum +
      (bcert.map fun e =>
        if e.2.1 then (e.2.2 : Int) * (ub[e.1]?.getD 0 : Int)
        else 0).sum < 0 := hrhs'
  have hsum_le := add_le_add hcert_le hbcert_le
  omega
