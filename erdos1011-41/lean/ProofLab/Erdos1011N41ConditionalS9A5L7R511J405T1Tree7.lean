import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Leaves9
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree3
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree4
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Tree6
import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node56 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 260 ≤ 0)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : 1 ≤ x 292)
    (hpath3 : 1 ≤ x 358)
    (hpath4 : 1 ≤ x 236)
    : False := by
  by_cases hsplit : x 141 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node52 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 141 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node55 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node57 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 260 ≤ 0)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : 1 ≤ x 292)
    (hpath3 : 1 ≤ x 358)
    : False := by
  by_cases hsplit : x 236 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node51 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 236 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node56 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node58 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 260 ≤ 0)
    (hpath1 : 1 ≤ x 230)
    (hpath2 : 1 ≤ x 292)
    : False := by
  by_cases hsplit : x 358 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node48 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 358 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node57 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node59 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 260 ≤ 0)
    (hpath1 : 1 ≤ x 230)
    : False := by
  by_cases hsplit : x 292 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node37 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 292 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node58 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node60 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 260 ≤ 0)
    : False := by
  by_cases hsplit : x 230 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node24 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 230 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node59 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node61 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : x 166 ≤ 0)
    (hpath3 : x 358 ≤ 0)
    (hpath4 : x 168 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf19 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node62 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : x 166 ≤ 0)
    (hpath3 : x 358 ≤ 0)
    (hpath4 : 1 ≤ x 168)
    : False := by
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_leaf18 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node63 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L7Rows, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L7Rows, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 260)
    (hpath1 : x 230 ≤ 0)
    (hpath2 : x 166 ≤ 0)
    (hpath3 : x 358 ≤ 0)
    : False := by
  by_cases hsplit : x 168 ≤ 0
  · exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node61 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 168 := by omega
    exact erdos1011_lp_n41_cond_s9a5l7_R511J405t1_node62 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

end ProofLab.Erdos1011N41
