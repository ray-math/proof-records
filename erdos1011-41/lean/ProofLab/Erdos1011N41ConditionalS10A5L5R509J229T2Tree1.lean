import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Leaves88
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Tree0
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node8 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : 1 ≤ x 748)
    (hpath5 : 1 ≤ x 613)
    (hpath6 : 1 ≤ x 35)
    (hpath7 : x 36 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf177 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node9 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : 1 ≤ x 748)
    (hpath5 : 1 ≤ x 613)
    (hpath6 : 1 ≤ x 35)
    (hpath7 : 1 ≤ x 36)
    : False := by
  apply erdos1011_lp_n41_cond_s10a5l5_R509J229t2_leaf176 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : 1 ≤ x 748)
    (hpath5 : 1 ≤ x 613)
    (hpath6 : 1 ≤ x 35)
    : False := by
  by_cases hsplit : x 36 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 36 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : 1 ≤ x 748)
    (hpath5 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 35 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 35 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node12 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    (hpath3 : 1 ≤ x 652)
    (hpath4 : 1 ≤ x 748)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node4 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node13 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    (hpath3 : 1 ≤ x 652)
    : False := by
  by_cases hsplit : x 748 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 748 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    (hpath2 : 1 ≤ x 532)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node2 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR509Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR509Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 516 ≤ 0)
    (hpath1 : 1 ≤ x 524)
    : False := by
  by_cases hsplit : x 532 ≤ 0
  · exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node1 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 532 := by omega
    exact erdos1011_lp_n41_cond_s10a5l5_R509J229t2_node14 x hrows hbounds hidx hpath0 hpath1 hr

end ProofLab.Erdos1011N41
