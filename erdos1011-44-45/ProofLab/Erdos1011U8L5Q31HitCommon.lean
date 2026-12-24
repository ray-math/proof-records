import ProofLab.Erdos1011U8L5Q31ACommon
import ProofLab.Erdos1011U8L5Q31BCommon
import ProofLab.Erdos1011Pricing8Models

/- s=8, ℓ=5, e=11 모델 q=31 hit 검사 정의. -/

def erdos1011CheckQ31Range (lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let m := lo + i
    !erdos1011Valid8 m ||
      erdos1011HitDataCheck erdos1011BadDataU8L5Q31A 8 31
        (erdos1011EdgesOfMask erdos1011Possible8 m) ||
      erdos1011HitDataCheck erdos1011BadDataU8L5Q31B 8 31
        (erdos1011EdgesOfMask erdos1011Possible8 m)

/-- q31 hit 검사 구간 분할 (2026-12-21, OOM 대응). -/
theorem erdos1011_checkQ31Range_append {lo a b : Nat}
    (h1 : erdos1011CheckQ31Range lo a = true)
    (h2 : erdos1011CheckQ31Range (lo + a) b = true) :
    erdos1011CheckQ31Range lo (a + b) = true := by
  unfold erdos1011CheckQ31Range at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_map, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp h2 i hi
  simpa only [Function.comp_apply, show lo + (a + i) = lo + a + i by omega]
    using h
