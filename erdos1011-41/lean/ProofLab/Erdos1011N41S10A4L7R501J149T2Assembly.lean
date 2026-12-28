import ProofLab.Erdos1011N41S10A4L7R501J149T2Leaves0
import ProofLab.Erdos1011N41S10A4L7R501J149T2Leaves1
import ProofLab.Erdos1011N41S10A4L7R501J149T2Leaves2
import ProofLab.Erdos1011N41S10A4L7R501J149T2Leaves3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 648 ≤ 0
  ·
    apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf12 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 648 := by omega
    by_cases hsplit1 : x 613 ≤ 0
    ·
      by_cases hsplit2 : x 680 ≤ 0
      ·
        apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf11 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 680 := by omega
        by_cases hsplit3 : x 696 ≤ 0
        ·
          apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf10 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 696 := by omega
          by_cases hsplit4 : x 772 ≤ 0
          ·
            apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf9 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 772 := by omega
            by_cases hsplit5 : x 776 ≤ 0
            ·
              apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf8 x ?_ hbounds ?_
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
            ·
              have hright5 : 1 ≤ x 776 := by omega
              by_cases hsplit6 : x 804 ≤ 0
              ·
                apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf7 x ?_ hbounds ?_
                · intro r hr
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6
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
                · intro r hr p hp
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6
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
              ·
                have hright6 : 1 ≤ x 804 := by omega
                by_cases hsplit7 : x 808 ≤ 0
                ·
                  apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf6 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 808 := by omega
                  by_cases hsplit8 : x 820 ≤ 0
                  ·
                    apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf5 x ?_ hbounds ?_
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
                    have hright8 : 1 ≤ x 820 := by omega
                    by_cases hsplit9 : x 428 ≤ 0
                    ·
                      apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf4 x ?_ hbounds ?_
                      · intro r hr
                        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
                        · subst r
                          simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                      · intro r hr p hp
                        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
                        · subst r
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                          subst p
                          decide
                    ·
                      have hright9 : 1 ≤ x 428 := by omega
                      by_cases hsplit10 : x 430 ≤ 0
                      ·
                        apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf3 x ?_ hbounds ?_
                        · intro r hr
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
                          · subst r
                            simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                          · subst r
                            simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                        · intro r hr p hp
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                          rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10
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
                          · subst r
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            subst p
                            decide
                          · subst r
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            subst p
                            decide
                      ·
                        have hright10 : 1 ≤ x 430 := by omega
                        by_cases hsplit11 : x 616 ≤ 0
                        ·
                          apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf2 x ?_ hbounds ?_
                          · intro r hr
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
                            · subst r
                              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                            · subst r
                              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                            · subst r
                              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                          · intro r hr p hp
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
                          have hright11 : 1 ≤ x 616 := by omega
                          apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf1 x ?_ hbounds ?_
                          · intro r hr
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
                            · subst r
                              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                            · subst r
                              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                            · subst r
                              simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                          · intro r hr p hp
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
      have hright1 : 1 ≤ x 613 := by omega
      apply erdos1011_lp_n41_s10a4l7_R501J149t2_leaf0 x ?_ hbounds ?_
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

#print axioms erdos1011_lp_n41_s10a4l7_R501J149t2_infeasible

end ProofLab.Erdos1011N41
