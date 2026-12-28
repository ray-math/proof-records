import ProofLab.Erdos1011N41S8L5R111J97T2Leaves0
import ProofLab.Erdos1011N41S8L5R111J97T2Leaves1
import ProofLab.Erdos1011N41S8L5R111J97T2Leaves2
import ProofLab.Erdos1011N41S8L5R111J97T2Leaves3
import ProofLab.Erdos1011N41S8L5R111J97T2Leaves4
import ProofLab.Erdos1011N41S8L5R111J97T2Leaves5
import ProofLab.Erdos1011N41S8L5R111J97T2Leaves6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 184 ≤ 0
  ·
    by_cases hsplit1 : x 200 ≤ 0
    ·
      apply erdos1011_lp_n41_s8l5_R111J97t2_leaf13 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 200 := by omega
      apply erdos1011_lp_n41_s8l5_R111J97t2_leaf12 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 184 := by omega
    by_cases hsplit1 : x 198 ≤ 0
    ·
      apply erdos1011_lp_n41_s8l5_R111J97t2_leaf11 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 198 := by omega
      by_cases hsplit2 : x 200 ≤ 0
      ·
        apply erdos1011_lp_n41_s8l5_R111J97t2_leaf10 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 200 := by omega
        by_cases hsplit3 : x 201 ≤ 0
        ·
          apply erdos1011_lp_n41_s8l5_R111J97t2_leaf9 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 201 := by omega
          by_cases hsplit4 : x 204 ≤ 0
          ·
            apply erdos1011_lp_n41_s8l5_R111J97t2_leaf8 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 204 := by omega
            by_cases hsplit5 : x 206 ≤ 0
            ·
              apply erdos1011_lp_n41_s8l5_R111J97t2_leaf7 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 206 := by omega
              by_cases hsplit6 : x 212 ≤ 0
              ·
                apply erdos1011_lp_n41_s8l5_R111J97t2_leaf6 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 212 := by omega
                by_cases hsplit7 : x 214 ≤ 0
                ·
                  apply erdos1011_lp_n41_s8l5_R111J97t2_leaf5 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 214 := by omega
                  by_cases hsplit8 : x 216 ≤ 0
                  ·
                    apply erdos1011_lp_n41_s8l5_R111J97t2_leaf4 x ?_ hbounds ?_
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
                    have hright8 : 1 ≤ x 216 := by omega
                    by_cases hsplit9 : x 229 ≤ 0
                    ·
                      by_cases hsplit10 : x 236 ≤ 0
                      ·
                        apply erdos1011_lp_n41_s8l5_R111J97t2_leaf3 x ?_ hbounds ?_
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
                        have hright10 : 1 ≤ x 236 := by omega
                        apply erdos1011_lp_n41_s8l5_R111J97t2_leaf2 x ?_ hbounds ?_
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
                      have hright9 : 1 ≤ x 229 := by omega
                      by_cases hsplit10 : x 260 ≤ 0
                      ·
                        apply erdos1011_lp_n41_s8l5_R111J97t2_leaf1 x ?_ hbounds ?_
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
                        have hright10 : 1 ≤ x 260 := by omega
                        apply erdos1011_lp_n41_s8l5_R111J97t2_leaf0 x ?_ hbounds ?_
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

#print axioms erdos1011_lp_n41_s8l5_R111J97t2_infeasible

end ProofLab.Erdos1011N41
