import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves0
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves1
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves2
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves3
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves4
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves5
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves6
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Leaves7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 652 ≤ 0
  ·
    by_cases hsplit1 : x 684 ≤ 0
    ·
      by_cases hsplit2 : x 613 ≤ 0
      ·
        apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf15 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 613 := by omega
        apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf14 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 684 := by omega
      by_cases hsplit2 : x 613 ≤ 0
      ·
        apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf13 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 613 := by omega
        apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf12 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 652 := by omega
    by_cases hsplit1 : x 628 ≤ 0
    ·
      by_cases hsplit2 : x 524 ≤ 0
      ·
        apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf11 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 524 := by omega
        by_cases hsplit3 : x 532 ≤ 0
        ·
          apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf10 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 532 := by omega
          by_cases hsplit4 : x 548 ≤ 0
          ·
            apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf9 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 548 := by omega
            by_cases hsplit5 : x 556 ≤ 0
            ·
              apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf8 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 556 := by omega
              by_cases hsplit6 : x 564 ≤ 0
              ·
                apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf7 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 564 := by omega
                by_cases hsplit7 : x 580 ≤ 0
                ·
                  apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf6 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 580 := by omega
                  by_cases hsplit8 : x 588 ≤ 0
                  ·
                    apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf5 x ?_ hbounds ?_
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
                    have hright8 : 1 ≤ x 588 := by omega
                    by_cases hsplit9 : x 596 ≤ 0
                    ·
                      apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf4 x ?_ hbounds ?_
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
                      have hright9 : 1 ≤ x 596 := by omega
                      by_cases hsplit10 : x 613 ≤ 0
                      ·
                        by_cases hsplit11 : x 616 ≤ 0
                        ·
                          apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf3 x ?_ hbounds ?_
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
                          apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf2 x ?_ hbounds ?_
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
                        have hright10 : 1 ≤ x 613 := by omega
                        apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf1 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 628 := by omega
      apply erdos1011_lp_n41_s10a6l5star_R511J229t3_leaf0 x ?_ hbounds ?_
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

#print axioms erdos1011_lp_n41_s10a6l5star_R511J229t3_infeasible

end ProofLab.Erdos1011N41
