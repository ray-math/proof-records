import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves0
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves1
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves2
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves3
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves4
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves5
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves6
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves7
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves8
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves9
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves10
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves11
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Leaves12
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_infeasible (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows, ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  by_cases hsplit0 : x 614 ≤ 0
  ·
    by_cases hsplit1 : x 620 ≤ 0
    ·
      apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf24 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 620 := by omega
      by_cases hsplit2 : x 868 ≤ 0
      ·
        by_cases hsplit3 : x 358 ≤ 0
        ·
          by_cases hsplit4 : x 372 ≤ 0
          ·
            by_cases hsplit5 : x 740 ≤ 0
            ·
              apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf23 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 740 := by omega
              apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf22 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 372 := by omega
            by_cases hsplit5 : x 630 ≤ 0
            ·
              by_cases hsplit6 : x 360 ≤ 0
              ·
                apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf21 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 360 := by omega
                apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf20 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 630 := by omega
              by_cases hsplit6 : x 360 ≤ 0
              ·
                apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf19 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 360 := by omega
                apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf18 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 358 := by omega
          apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf17 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 868 := by omega
        by_cases hsplit3 : x 358 ≤ 0
        ·
          by_cases hsplit4 : x 262 ≤ 0
          ·
            by_cases hsplit5 : x 374 ≤ 0
            ·
              by_cases hsplit6 : x 360 ≤ 0
              ·
                apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf16 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 360 := by omega
                apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf15 x ?_ hbounds ?_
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
              have hright5 : 1 ≤ x 374 := by omega
              by_cases hsplit6 : x 372 ≤ 0
              ·
                by_cases hsplit7 : x 360 ≤ 0
                ·
                  apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf14 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 360 := by omega
                  apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf13 x ?_ hbounds ?_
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
                have hright6 : 1 ≤ x 372 := by omega
                by_cases hsplit7 : x 360 ≤ 0
                ·
                  apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf12 x ?_ hbounds ?_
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
                  have hright7 : 1 ≤ x 360 := by omega
                  apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf11 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 262 := by omega
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf10 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 358 := by omega
          apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf9 x ?_ hbounds ?_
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
    have hright0 : 1 ≤ x 614 := by omega
    by_cases hsplit1 : x 740 ≤ 0
    ·
      by_cases hsplit2 : x 358 ≤ 0
      ·
        by_cases hsplit3 : x 372 ≤ 0
        ·
          by_cases hsplit4 : x 360 ≤ 0
          ·
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf8 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 360 := by omega
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf7 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 372 := by omega
          by_cases hsplit4 : x 360 ≤ 0
          ·
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf6 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 360 := by omega
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf5 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 358 := by omega
        apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf4 x ?_ hbounds ?_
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
      have hright1 : 1 ≤ x 740 := by omega
      by_cases hsplit2 : x 358 ≤ 0
      ·
        by_cases hsplit3 : x 372 ≤ 0
        ·
          apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf3 x ?_ hbounds ?_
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
          have hright3 : 1 ≤ x 372 := by omega
          by_cases hsplit4 : x 360 ≤ 0
          ·
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf2 x ?_ hbounds ?_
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
            have hright4 : 1 ≤ x 360 := by omega
            apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf1 x ?_ hbounds ?_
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
        have hright2 : 1 ≤ x 358 := by omega
        apply erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf0 x ?_ hbounds ?_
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

#print axioms erdos1011_lp_n41_cond_s10a5l9_R983J597t2_infeasible
end ProofLab.Erdos1011N41
