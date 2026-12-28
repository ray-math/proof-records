import ProofLab.Erdos1011N41S9A4L7R247J149T3Leaves0
import ProofLab.Erdos1011N41S9A4L7R247J149T3Leaves1
import ProofLab.Erdos1011N41S9A4L7R247J149T3Leaves2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 260 ≤ 0
  ·
    by_cases hsplit1 : x 357 ≤ 0
    ·
      apply erdos1011_lp_n41_s9a4l7_R247J149t3_leaf5 x ?_ hbounds ?_
      · intro r hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hbase | hbr0 | hbr1
        · exact hrows r hbase
        · subst r
          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
        · subst r
          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
      · intro r hr p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hbase | hbr0 | hbr1
        · exact hidx r hbase p hp
        · subst r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          decide
        · subst r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          decide
    ·
      have hright1 : 1 ≤ x 357 := by omega
      apply erdos1011_lp_n41_s9a4l7_R247J149t3_leaf4 x ?_ hbounds ?_
      · intro r hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hbase | hbr0 | hbr1
        · exact hrows r hbase
        · subst r
          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
        · subst r
          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
      · intro r hr p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hbase | hbr0 | hbr1
        · exact hidx r hbase p hp
        · subst r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          decide
        · subst r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          decide
  ·
    have hright0 : 1 ≤ x 260 := by omega
    by_cases hsplit1 : x 296 ≤ 0
    ·
      by_cases hsplit2 : x 420 ≤ 0
      ·
        by_cases hsplit3 : x 357 ≤ 0
        ·
          apply erdos1011_lp_n41_s9a4l7_R247J149t3_leaf3 x ?_ hbounds ?_
          · intro r hr
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
            · exact hrows r hbase
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
          · intro r hr p hp
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
            · exact hidx r hbase p hp
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
        ·
          have hright3 : 1 ≤ x 357 := by omega
          apply erdos1011_lp_n41_s9a4l7_R247J149t3_leaf2 x ?_ hbounds ?_
          · intro r hr
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
            · exact hrows r hbase
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
            · subst r
              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
          · intro r hr p hp
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
            · exact hidx r hbase p hp
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
            · subst r
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst p
              decide
      ·
        have hright2 : 1 ≤ x 420 := by omega
        apply erdos1011_lp_n41_s9a4l7_R247J149t3_leaf1 x ?_ hbounds ?_
        · intro r hr
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with hbase | hbr0 | hbr1 | hbr2
          · exact hrows r hbase
          · subst r
            simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
          · subst r
            simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
          · subst r
            simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
        · intro r hr p hp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with hbase | hbr0 | hbr1 | hbr2
          · exact hidx r hbase p hp
          · subst r
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst p
            decide
          · subst r
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst p
            decide
          · subst r
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst p
            decide
    ·
      have hright1 : 1 ≤ x 296 := by omega
      apply erdos1011_lp_n41_s9a4l7_R247J149t3_leaf0 x ?_ hbounds ?_
      · intro r hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hbase | hbr0 | hbr1
        · exact hrows r hbase
        · subst r
          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
        · subst r
          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
      · intro r hr p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hbase | hbr0 | hbr1
        · exact hidx r hbase p hp
        · subst r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          decide
        · subst r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst p
          decide

#print axioms erdos1011_lp_n41_s9a4l7_R247J149t3_infeasible

end ProofLab.Erdos1011N41
