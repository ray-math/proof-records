import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import ProofLab.Erdos1011Pricing

/- Erdős #1011 잔여 지지집합족의 surplus 인터페이스 (2026-12-20).

잔여 그래프 R(정점 s개)의 독립집합 마스크 족 A, B에 대해
  surplus(A,B) = Σ_{I∈A}|I| + Σ_{J∈B}|J| - #{교차하는 (I,J) 쌍}
이다. 가격 인증서(Erdos1011Pricing*.lean)는 행 값 검사를 통해
weight(P) 상한을 주고, coverage+slack 논법은
  surplus = weight(P) - slack(P,B) + Σ_{I∈A∖P}(|I| - cross_B(I))
항등식과 DegreeCompatible(|I| ≤ cross_B(I))로 surplus를 bound한다.
이 파일은 그 항등식과 bound를 마스크·Finset 언어로 형식화한다.
P는 B를 지배하는 A의 부분족, slack(P,B) = Σ_{J∈B}(hits_P(J)-|J|)이다.

아직 없는 것: 행 값 검사에서 weight(P) ≤ W를 뽑는 가격 보조정리
(Agrawal supportSurplus_le_of_values의 마스크 버전), tight 합집합
S와 min|F|를 통한 slack 하한, rainbow 조건의 형식화와 structured
시스템 행 생성. 목록은 notes/erdos1011.md 참조.
-/

/-- 마스크의 크기 (s ≤ 16인 잔여에서 쓴다). -/
abbrev erdos1011MaskSize (m : Nat) : Nat := erdos1011Weight16 m

/-- 족 B 중 마스크 I와 교차하는 원소 수. -/
def erdos1011CrossCount (B : Finset Nat) (I : Nat) : Nat :=
  (B.filter fun J => I &&& J != 0).card

/-- 지지집합족의 잉여 surplus(A,B). -/
def erdos1011Surplus (A B : Finset Nat) : Int :=
  (∑ I ∈ A, (erdos1011MaskSize I : Int)) +
  (∑ J ∈ B, (erdos1011MaskSize J : Int)) -
  (∑ I ∈ A, (erdos1011CrossCount B I : Int))

/-- 족의 가중치 weight(P) = Σ_{I∈P}|I|. -/
def erdos1011Weight (P : Finset Nat) : Int :=
  ∑ I ∈ P, (erdos1011MaskSize I : Int)

/-- slack(P,B) = Σ_{J∈B}(hits_P(J) - |J|). -/
def erdos1011Slack (P B : Finset Nat) : Int :=
  ∑ J ∈ B, ((erdos1011CrossCount P J : Int) - erdos1011MaskSize J)

/-- DegreeCompatible: 각 원소의 크기 이하로 반대쪽과 교차한다.
차수합 최대 간선의 끝점 차수 조건에서 나온다. -/
def Erdos1011DegreeCompatible (A B : Finset Nat) : Prop :=
  (∀ I ∈ A, erdos1011MaskSize I ≤ erdos1011CrossCount B I) ∧
  (∀ J ∈ B, erdos1011MaskSize J ≤ erdos1011CrossCount A J)

/-- coverage: 잔여 정점 전체가 족의 합집합에 들어간다.
극단 그래프가 간선-극대 삼각형-없음(mtf)인 데서 나온다. -/
def Erdos1011Coverage (s : Nat) (A : Finset Nat) : Prop :=
  ∀ v, v < s → ∃ I ∈ A, I.testBit v = true

/-- 교차 쌍 이중 세기: Σ_{J∈B} hits_P(J) = Σ_{I∈P} cross_B(I). -/
theorem erdos1011_cross_double_count (P B : Finset Nat) :
    (∑ J ∈ B, (erdos1011CrossCount P J : Int)) =
      ∑ I ∈ P, (erdos1011CrossCount B I : Int) := by
  have hcard : ∀ (F : Finset Nat) (I : Nat),
      (erdos1011CrossCount F I : Int) =
        ∑ J ∈ F, (if I &&& J != 0 then (1 : Int) else 0) := by
    intro F I
    unfold erdos1011CrossCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro J _
    by_cases h : I &&& J != 0 <;> simp [h]
  rw [Finset.sum_congr rfl (fun J _ => hcard P J),
    Finset.sum_congr rfl (fun I _ => hcard B I),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  rw [Nat.and_comm]

/-- surplus 항등식: P ⊆ A이면
surplus = weight(P) - slack(P,B) + Σ_{I∈A∖P}(|I|-cross_B(I)). -/
theorem erdos1011_surplus_eq (A B P : Finset Nat) (hP : P ⊆ A) :
    erdos1011Surplus A B =
      erdos1011Weight P - erdos1011Slack P B +
        ∑ I ∈ A \ P,
          ((erdos1011MaskSize I : Int) - erdos1011CrossCount B I) := by
  unfold erdos1011Surplus erdos1011Weight erdos1011Slack
  rw [Finset.sum_sub_distrib, erdos1011_cross_double_count P B]
  have hsplit : ∀ f : Nat → Int,
      (∑ I ∈ A, f I) = (∑ I ∈ P, f I) + ∑ I ∈ A \ P, f I := by
    intro f
    rw [← Finset.sum_sdiff hP]
    ring
  rw [hsplit (fun I => (erdos1011MaskSize I : Int)),
    hsplit (fun I => (erdos1011CrossCount B I : Int)),
    Finset.sum_sub_distrib]
  ring

/-- DegreeCompatible이면 surplus ≤ weight(P) - slack(P,B).
가격 bound(weight(P) ≤ W)와 slack 하한(slack ≥ k)이 결합하면
surplus ≤ W - k가 된다. -/
theorem erdos1011_surplus_le_weight_sub_slack (A B P : Finset Nat)
    (hP : P ⊆ A)
    (hDC : ∀ I ∈ A, erdos1011MaskSize I ≤ erdos1011CrossCount B I) :
    erdos1011Surplus A B ≤
      erdos1011Weight P - erdos1011Slack P B := by
  rw [erdos1011_surplus_eq A B P hP]
  have hnonpos :
      (∑ I ∈ A \ P,
        ((erdos1011MaskSize I : Int) - erdos1011CrossCount B I)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro I hI
    have hIA : I ∈ A := (Finset.mem_sdiff.mp hI).1
    have h := hDC I hIA
    have h' : (erdos1011MaskSize I : Int) ≤ erdos1011CrossCount B I := by
      exact_mod_cast h
    omega
  omega

/-- 가격+slack 결합의 최종 형태. -/
theorem erdos1011_surplus_le_of_weight_slack (A B P : Finset Nat)
    (hP : P ⊆ A)
    (hDC : ∀ I ∈ A, erdos1011MaskSize I ≤ erdos1011CrossCount B I)
    {W k : Int}
    (hW : erdos1011Weight P ≤ W) (hk : k ≤ erdos1011Slack P B) :
    erdos1011Surplus A B ≤ W - k := by
  have h := erdos1011_surplus_le_weight_sub_slack A B P hP hDC
  omega
