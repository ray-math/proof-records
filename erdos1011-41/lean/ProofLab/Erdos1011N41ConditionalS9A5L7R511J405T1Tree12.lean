import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Leaves0
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree10
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree11
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree7
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree8
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node96 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : 1 ≤ x 364)
    (hpath3 : 1 ≤ x 358)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf0 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node97 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : 1 ≤ x 364)
    : False := by
  by_cases hsplit : x 358 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node95 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 358 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node96 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node98 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : 1 ≤ x 230)
    : False := by
  by_cases hsplit : x 364 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node86 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 364 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node97 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node99 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    : False := by
  by_cases hsplit : x 230 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node69 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 230 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node98 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node100 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    : False := by
  by_cases hsplit : x 260 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node60 x hrows hbounds hidx hsplit
  · have hr : 1 ≤ x 260 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node99 x hrows hbounds hidx hr

end ProofLab.Erdos1011N41
