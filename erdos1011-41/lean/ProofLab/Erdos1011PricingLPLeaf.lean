import ProofLab.Erdos1011PricingLP

/- LP/Farkas 잎 래퍼 (리터럴 행 목록 버전). 생성 파일은 행을
리터럴로 제시하고 erdos1011LPRows와 같음을 한 번만 검사한 뒤,
잎마다 리터럴 행에 대한 Farkas 검사를 돌린다. -/

theorem erdos1011_lp_leaf_infeasible_rows
    (rows branch : List Erdos1011Row)
    (cert : List Erdos1011CertEntry)
    (bcert : List Erdos1011BoundEntry)
    (hcheck : erdos1011FarkasCheckTree 12 (rows ++ branch)
      erdos1011LPUb cert bcert = true)
    (x : Nat → Int)
    (hrows : ∀ r ∈ rows ++ branch, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ rows ++ branch, ∀ p ∈ r.coeffs, p.1 < 4096) :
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

#print axioms erdos1011_lp_leaf_infeasible_rows
