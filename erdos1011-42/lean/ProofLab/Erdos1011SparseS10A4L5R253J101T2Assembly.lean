import ProofLab.Erdos1011SparseS10A4L5R253J101T2Leaves0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a4l5_R253J101t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 73 21 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 73 21 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 500 ≤ 0
  ·
    apply erdos1011_lp_s10a4l5_R253J101t2_leaf1 x ?_ hbounds ?_
    · intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hbase | hbr0
      · exact hrows r hbase
      · subst r
        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · intro r hr p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hbase | hbr0
      · exact hidx r hbase p hp
      · subst r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst p
        decide
  ·
    have hright0 : 1 ≤ x 500 := by omega
    apply erdos1011_lp_s10a4l5_R253J101t2_leaf0 x ?_ hbounds ?_
    · intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hbase | hbr0
      · exact hrows r hbase
      · subst r
        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · intro r hr p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hbase | hbr0
      · exact hidx r hbase p hp
      · subst r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst p
        decide

#print axioms erdos1011_lp_s10a4l5_R253J101t2_infeasible
