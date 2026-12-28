import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Leaves77
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Leaves78
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Leaves79
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node0 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : x 628 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf158 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node1 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    (hpath6 : 1 ≤ x 628)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf157 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node2 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    (hpath5 : x 616 ≤ 0)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node0 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node1 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node3 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    (hpath5 : 1 ≤ x 616)
    (hpath6 : x 518 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf156 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node4 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    (hpath5 : 1 ≤ x 616)
    (hpath6 : 1 ≤ x 518)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf155 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node5 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    (hpath5 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 518 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 518 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node4 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node6 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : x 678 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node2 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_node7 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : x 613 ≤ 0)
    (hpath2 : x 676 ≤ 0)
    (hpath3 : x 614 ≤ 0)
    (hpath4 : 1 ≤ x 678)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf154 x ?_ hbounds ?_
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

end ProofLab.Erdos1011N41
