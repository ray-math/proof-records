import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Leaves33
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Leaves34
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree0
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Tree2
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 548 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node0 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 628 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf69 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 440 ≤ 0)
    (hpath6 : x 616 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf68 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 440 ≤ 0)
    (hpath6 : 1 ≤ x 616)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf67 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : x 440 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    (hpath5 : 1 ≤ x 440)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_leaf66 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : 1 ≤ x 628)
    : False := by
  by_cases hsplit : x 440 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 440 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR1013Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR1013Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 436 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : 1 ≤ x 548)
    (hpath3 : x 676 ≤ 0)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

end ProofLab.Erdos1011N41
