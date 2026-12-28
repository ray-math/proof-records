import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Leaves2
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Leaves3
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree9
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node80 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    (hpath3 : x 166 ≤ 0)
    (hpath4 : x 172 ≤ 0)
    (hpath5 : 1 ≤ x 236)
    (hpath6 : 1 ≤ x 358)
    : False := by
  by_cases hsplit : x 141 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node78 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 141 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node79 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node81 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    (hpath3 : x 166 ≤ 0)
    (hpath4 : x 172 ≤ 0)
    (hpath5 : 1 ≤ x 236)
    : False := by
  by_cases hsplit : x 358 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node77 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 358 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node80 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node82 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    (hpath3 : x 166 ≤ 0)
    (hpath4 : x 172 ≤ 0)
    : False := by
  by_cases hsplit : x 236 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node72 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 236 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node81 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node83 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    (hpath3 : x 166 ≤ 0)
    (hpath4 : 1 ≤ x 172)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf7 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node84 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    (hpath3 : x 166 ≤ 0)
    : False := by
  by_cases hsplit : x 172 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node82 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 172 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node83 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node85 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    (hpath3 : 1 ≤ x 166)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf6 x ?_ hbounds ?_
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node86 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : x 364 ≤ 0)
    : False := by
  by_cases hsplit : x 166 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node84 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 166 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node85 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node87 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : 1 ≤ x 364)
    (hpath3 : x 358 ≤ 0)
    (hpath4 : x 168 ≤ 0)
    (hpath5 : x 182 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf5 x ?_ hbounds ?_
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

end ProofLab.Erdos1011N41
