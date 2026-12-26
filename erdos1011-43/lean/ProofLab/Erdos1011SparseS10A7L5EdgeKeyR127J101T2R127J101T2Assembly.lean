import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Leaves0
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Leaves1
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Leaves2
import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Leaves3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 653 ≤ 0
  ·
    by_cases hsplit1 : x 680 ≤ 0
    ·
      apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf15 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 680 := by omega
      apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf14 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 653 := by omega
    by_cases hsplit1 : x 744 ≤ 0
    ·
      by_cases hsplit2 : x 677 ≤ 0
      ·
        by_cases hsplit3 : x 741 ≤ 0
        ·
          by_cases hsplit4 : x 869 ≤ 0
          ·
            apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf13 x ?_ hbounds ?_
            · intro r hr
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
              · exact hrows r hbase
              · subst r
                simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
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
              · subst r
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                subst p
                decide
          ·
            have hright4 : 1 ≤ x 869 := by omega
            apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf12 x ?_ hbounds ?_
            · intro r hr
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
              · exact hrows r hbase
              · subst r
                simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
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
              · subst r
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                subst p
                decide
        ·
          have hright3 : 1 ≤ x 741 := by omega
          apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf11 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 677 := by omega
        apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf10 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 744 := by omega
      by_cases hsplit2 : x 664 ≤ 0
      ·
        apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf9 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 664 := by omega
        by_cases hsplit3 : x 660 ≤ 0
        ·
          apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf8 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 660 := by omega
          by_cases hsplit4 : x 662 ≤ 0
          ·
            apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf7 x ?_ hbounds ?_
            · intro r hr
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
              · exact hrows r hbase
              · subst r
                simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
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
              · subst r
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                subst p
                decide
          ·
            have hright4 : 1 ≤ x 662 := by omega
            by_cases hsplit5 : x 677 ≤ 0
            ·
              by_cases hsplit6 : x 654 ≤ 0
              ·
                by_cases hsplit7 : x 680 ≤ 0
                ·
                  apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf6 x ?_ hbounds ?_
                  · intro r hr
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
                    · exact hrows r hbase
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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
                  have hright7 : 1 ≤ x 680 := by omega
                  apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf5 x ?_ hbounds ?_
                  · intro r hr
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
                    · exact hrows r hbase
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                    · subst r
                      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7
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
                have hright6 : 1 ≤ x 654 := by omega
                by_cases hsplit7 : x 678 ≤ 0
                ·
                  by_cases hsplit8 : x 680 ≤ 0
                  ·
                    apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf4 x ?_ hbounds ?_
                    · intro r hr
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
                      · exact hrows r hbase
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
                      · subst r
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                        subst p
                        decide
                  ·
                    have hright8 : 1 ≤ x 680 := by omega
                    apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf3 x ?_ hbounds ?_
                    · intro r hr
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
                      · exact hrows r hbase
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
                      · subst r
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                        subst p
                        decide
                ·
                  have hright7 : 1 ≤ x 678 := by omega
                  by_cases hsplit8 : x 680 ≤ 0
                  ·
                    apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf2 x ?_ hbounds ?_
                    · intro r hr
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
                      · exact hrows r hbase
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
                      · subst r
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                        subst p
                        decide
                  ·
                    have hright8 : 1 ≤ x 680 := by omega
                    apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf1 x ?_ hbounds ?_
                    · intro r hr
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
                      · exact hrows r hbase
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · subst r
                        simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                      rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
                      · subst r
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                        subst p
                        decide
            ·
              have hright5 : 1 ≤ x 677 := by omega
              apply erdos1011_lp_s10a7l5edge_R127J101t2_leaf0 x ?_ hbounds ?_
              · intro r hr
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
                · exact hrows r hbase
                · subst r
                  simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                · subst r
                  simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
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
                rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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
                · subst r
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  subst p
                  decide
                · subst r
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  subst p
                  decide

#print axioms erdos1011_lp_s10a7l5edge_R127J101t2_infeasible
