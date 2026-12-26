import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Leaves0
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Leaves1
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Leaves2
import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Leaves3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 613 ≤ 0
  ·
    by_cases hsplit1 : x 616 ≤ 0
    ·
      by_cases hsplit2 : x 644 ≤ 0
      ·
        apply erdos1011_lp_s10a5l5_R253J101t3_leaf15 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 644 := by omega
        apply erdos1011_lp_s10a5l5_R253J101t3_leaf14 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 616 := by omega
      apply erdos1011_lp_s10a5l5_R253J101t3_leaf13 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 613 := by omega
    by_cases hsplit1 : x 566 ≤ 0
    ·
      apply erdos1011_lp_s10a5l5_R253J101t3_leaf12 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 566 := by omega
      by_cases hsplit2 : x 568 ≤ 0
      ·
        apply erdos1011_lp_s10a5l5_R253J101t3_leaf11 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 568 := by omega
        by_cases hsplit3 : x 580 ≤ 0
        ·
          apply erdos1011_lp_s10a5l5_R253J101t3_leaf10 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 580 := by omega
          by_cases hsplit4 : x 582 ≤ 0
          ·
            apply erdos1011_lp_s10a5l5_R253J101t3_leaf9 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 582 := by omega
            by_cases hsplit5 : x 584 ≤ 0
            ·
              apply erdos1011_lp_s10a5l5_R253J101t3_leaf8 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 584 := by omega
              by_cases hsplit6 : x 588 ≤ 0
              ·
                apply erdos1011_lp_s10a5l5_R253J101t3_leaf7 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 588 := by omega
                by_cases hsplit7 : x 596 ≤ 0
                ·
                  apply erdos1011_lp_s10a5l5_R253J101t3_leaf6 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 596 := by omega
                  by_cases hsplit8 : x 581 ≤ 0
                  ·
                    apply erdos1011_lp_s10a5l5_R253J101t3_leaf5 x ?_ hbounds ?_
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
                    have hright8 : 1 ≤ x 581 := by omega
                    by_cases hsplit9 : x 616 ≤ 0
                    ·
                      apply erdos1011_lp_s10a5l5_R253J101t3_leaf4 x ?_ hbounds ?_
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
                      have hright9 : 1 ≤ x 616 := by omega
                      by_cases hsplit10 : x 644 ≤ 0
                      ·
                        apply erdos1011_lp_s10a5l5_R253J101t3_leaf3 x ?_ hbounds ?_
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
                        have hright10 : 1 ≤ x 644 := by omega
                        by_cases hsplit11 : x 676 ≤ 0
                        ·
                          apply erdos1011_lp_s10a5l5_R253J101t3_leaf2 x ?_ hbounds ?_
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
                          have hright11 : 1 ≤ x 676 := by omega
                          by_cases hsplit12 : x 748 ≤ 0
                          ·
                            apply erdos1011_lp_s10a5l5_R253J101t3_leaf1 x ?_ hbounds ?_
                            · intro r hr
                              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
                              · subst r
                                simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                            · intro r hr p hp
                              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
                              · subst r
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                                subst p
                                decide
                          ·
                            have hright12 : 1 ≤ x 748 := by omega
                            apply erdos1011_lp_s10a5l5_R253J101t3_leaf0 x ?_ hbounds ?_
                            · intro r hr
                              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
                              · subst r
                                simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
                            · intro r hr p hp
                              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                              rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
                              · subst r
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                                subst p
                                decide

#print axioms erdos1011_lp_s10a5l5_R253J101t3_infeasible
