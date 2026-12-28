import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Leaves0
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Leaves1
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Leaves2
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Leaves3
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Leaves4
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Leaves5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 646 ≤ 0
  ·
    by_cases hsplit1 : x 568 ≤ 0
    ·
      apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf10 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 568 := by omega
      by_cases hsplit2 : x 613 ≤ 0
      ·
        by_cases hsplit3 : x 616 ≤ 0
        ·
          apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf9 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 616 := by omega
          apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf8 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 613 := by omega
        apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf7 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 646 := by omega
    by_cases hsplit1 : x 654 ≤ 0
    ·
      apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf6 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 654 := by omega
      by_cases hsplit2 : x 772 ≤ 0
      ·
        apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf5 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 772 := by omega
        by_cases hsplit3 : x 568 ≤ 0
        ·
          apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf4 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 568 := by omega
          by_cases hsplit4 : x 902 ≤ 0
          ·
            apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf3 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 902 := by omega
            by_cases hsplit5 : x 628 ≤ 0
            ·
              by_cases hsplit6 : x 804 ≤ 0
              ·
                apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf2 x ?_ hbounds ?_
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
                apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf1 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 628 := by omega
              apply erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf0 x ?_ hbounds ?_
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

#print axioms erdos1011_lp_n41_s10a6l7edge_R191J149t3_infeasible

end ProofLab.Erdos1011N41
