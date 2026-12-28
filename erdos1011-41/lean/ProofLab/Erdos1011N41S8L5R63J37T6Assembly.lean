import ProofLab.Erdos1011N41S8L5R63J37T6Leaves0
import ProofLab.Erdos1011N41S8L5R63J37T6Leaves1
import ProofLab.Erdos1011N41S8L5R63J37T6Leaves2
import ProofLab.Erdos1011N41S8L5R63J37T6Leaves3
import ProofLab.Erdos1011N41S8L5R63J37T6Leaves4
import ProofLab.Erdos1011N41S8L5R63J37T6Leaves5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t6_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 6, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 200 ≤ 0
  ·
    by_cases hsplit1 : x 201 ≤ 0
    ·
      apply erdos1011_lp_n41_s8l5_R63J37t6_leaf10 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 201 := by omega
      apply erdos1011_lp_n41_s8l5_R63J37t6_leaf9 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 200 := by omega
    by_cases hsplit1 : x 201 ≤ 0
    ·
      apply erdos1011_lp_n41_s8l5_R63J37t6_leaf8 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 201 := by omega
      by_cases hsplit2 : x 204 ≤ 0
      ·
        apply erdos1011_lp_n41_s8l5_R63J37t6_leaf7 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 204 := by omega
        by_cases hsplit3 : x 293 ≤ 0
        ·
          apply erdos1011_lp_n41_s8l5_R63J37t6_leaf6 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 293 := by omega
          by_cases hsplit4 : x 296 ≤ 0
          ·
            apply erdos1011_lp_n41_s8l5_R63J37t6_leaf5 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 296 := by omega
            by_cases hsplit5 : x 297 ≤ 0
            ·
              apply erdos1011_lp_n41_s8l5_R63J37t6_leaf4 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 297 := by omega
              by_cases hsplit6 : x 212 ≤ 0
              ·
                apply erdos1011_lp_n41_s8l5_R63J37t6_leaf3 x ?_ hbounds ?_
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
                by_cases hsplit7 : x 216 ≤ 0
                ·
                  apply erdos1011_lp_n41_s8l5_R63J37t6_leaf2 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 216 := by omega
                  by_cases hsplit8 : x 229 ≤ 0
                  ·
                    apply erdos1011_lp_n41_s8l5_R63J37t6_leaf1 x ?_ hbounds ?_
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
                    have hright8 : 1 ≤ x 229 := by omega
                    apply erdos1011_lp_n41_s8l5_R63J37t6_leaf0 x ?_ hbounds ?_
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

#print axioms erdos1011_lp_n41_s8l5_R63J37t6_infeasible

end ProofLab.Erdos1011N41
