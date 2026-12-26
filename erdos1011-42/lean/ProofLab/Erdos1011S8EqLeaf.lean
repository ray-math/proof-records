import ProofLab.Erdos1011S8EqRows

/- Erdős #1011 s=8 등호 구조 잎 래퍼 (리터럴 행 목록 버전,
2026-12-21 착수, 빌드 검증 전).

생성 파일(scripts/erdos1011/s8eq_leaf_emit.py)은 타입마다
리터럴 행 청크를 한 번만 제시하고 erdos1011S8EqRows와 같음을
decide +kernel로 한 번 검사한 뒤, 잎마다 리터럴 행에 대한
Farkas 검사를 돌린다. 행 생성식(채색 열거 포함)을 잎마다
다시 평가하지 않기 위해서다. 이 파일은 그 리터럴 행 버전
래퍼다 (Erdos1011PricingLPLeaf의 s8eq 대응물). -/

/-- 리터럴 행 목록에 대한 Farkas 잎 래퍼. ub는
erdos1011S8EqUb smax, 경계 형태는
erdos1011_s8eq_leaf_infeasible과 같다. -/
theorem erdos1011_s8eq_leaf_infeasible_rows
    {smax : Nat} (rows branch : List Erdos1011Row)
    (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hcheck : erdos1011FarkasCheckTree 12 (rows ++ branch)
      (erdos1011S8EqUb smax) cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ rows ++ branch, r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧
      x j ≤ (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1))
    (hidx : ∀ r ∈ rows ++ branch, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_farkasTree_sound 12 _ (erdos1011S8EqUb smax)
    cert bcert x hcheck hidx hrows
  intro j hj
  rw [erdos1011_s8eqUb_length] at hj
  have h := hbounds j hj
  refine ⟨h.1, ?_⟩
  rw [erdos1011_s8eqUb_getD, if_pos hj]
  by_cases hc : 2916 ≤ j ∧ j < 3172 <;> simp [hc] at h ⊢ <;> omega

#print axioms erdos1011_s8eq_leaf_infeasible_rows
